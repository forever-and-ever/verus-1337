//! Lower typed, optimized rustc MIR directly to fixed-width AIR operations.
//! Acyclic CFGs need only one reachability bit per block. No path sampling or
//! loop unrolling. The success edge of a Rust assert is taken only after
//! proving its predicate, so unwinding cannot mask an inequivalent result.

use super::memory::Memory;
use super::{
    Access, Check, Input, Model, Scalar, Shape, assertion, assign, block, branch, input, length,
    probe, result, var,
};
use air::ast::{BinaryOp as Bin, Decl, Expr, ExprX, Ident, Stmt, UnaryOp as Un};
use air::ast_util::{
    ident_var, mk_and, mk_bit_vec, mk_const_bool, mk_eq, mk_false, mk_implies, mk_ite, mk_not,
    mk_or, mk_true, mk_xor,
};
use rustc_middle::mir::{
    AggregateKind, BasicBlock, BinOp, Body, CastKind, Local, Operand, Place, PlaceElem,
    RETURN_PLACE, RawPtrKind, Rvalue, START_BLOCK, StatementKind, TerminatorKind, UnOp, traversal,
};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{Ty, TyCtxt, TyKind};
use std::collections::HashSet;
use std::sync::Arc;

impl Input {
    fn rust<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Check<Self> {
        let (access, ty) = match ty.kind() {
            TyKind::Ref(_, ty, mutability) => {
                (if mutability.is_mut() { Access::Unique } else { Access::Shared }, *ty)
            }
            _ => (Access::Value, ty),
        };
        let (shape, item) = match ty.kind() {
            TyKind::Array(element, count) => {
                let len = count.try_to_target_usize(tcx).ok_or("expected a fixed array length")?;
                (Shape::Array(len), *element)
            }
            TyKind::Slice(element) if access != Access::Value => (Shape::Slice, *element),
            _ => (Shape::Cell, ty),
        };
        Ok(Self { access, shape, element: Scalar::rust(tcx, item)? })
    }
}

impl Scalar {
    fn rust(tcx: TyCtxt<'_>, ty: Ty<'_>) -> Check<Self> {
        let word = tcx.data_layout.pointer_size().bits();
        match ty.kind() {
            TyKind::Bool => Ok(Self::Bool),
            TyKind::Uint(u) => Ok(Self::Unsigned(u.bit_width().unwrap_or(word) as u32)),
            TyKind::Int(i) => Ok(Self::Signed(i.bit_width().unwrap_or(word) as u32)),
            _ => Err(format!("unsupported MIR type {ty}")),
        }
    }

    fn width(self) -> Check<u32> {
        match self {
            Self::Bool => Err("expected an integer operand".into()),
            Self::Signed(w) | Self::Unsigned(w) => Ok(w),
        }
    }

    fn signed(self) -> bool {
        matches!(self, Self::Signed(_))
    }

    fn constant(self, n: u128) -> Expr {
        match self {
            Self::Bool => mk_const_bool(n != 0),
            Self::Signed(w) | Self::Unsigned(w) => mk_bit_vec(n, w),
        }
    }

    fn cast(self, value: &Expr, width: u32) -> Expr {
        let w = match self {
            Self::Bool => return mk_ite(value, &mk_bit_vec(1, width), &mk_bit_vec(0, width)),
            Self::Signed(w) | Self::Unsigned(w) => w,
        };
        if w == width {
            value.clone()
        } else if w > width {
            unary(Un::BitExtract(width - 1, 0), value)
        } else if self.signed() {
            unary(Un::BitSignExtend(width - w), value)
        } else {
            unary(Un::BitZeroExtend(width - w), value)
        }
    }
}

fn unary(op: Un, x: &Expr) -> Expr {
    Arc::new(ExprX::Unary(op, x.clone()))
}

fn binary(op: Bin, x: &Expr, y: &Expr) -> Expr {
    Arc::new(ExprX::Binary(op, x.clone(), y.clone()))
}

fn local(id: Local) -> Ident {
    Arc::new(format!("mir%{}", id.index()))
}

fn field(id: Local, i: usize) -> Ident {
    Arc::new(format!("mir%{}%{i}", id.index()))
}

fn reached(block: BasicBlock) -> Ident {
    Arc::new(format!("at%{}", block.index()))
}

fn place(p: Place<'_>) -> Check<Ident> {
    match p.projection.as_slice() {
        [] => Ok(local(p.local)),
        [PlaceElem::Field(i, _)] => Ok(field(p.local, i.index())),
        _ => Err(format!("unsupported MIR place {p:?}")),
    }
}

enum Address {
    Register(Ident),
    Buffer(usize, Scalar, Expr),
}

struct Encoder<'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'tcx Body<'tcx>,
    bounds: Vec<Stmt>,
    memory: Memory,
    division_width: Option<u32>,
}

impl<'tcx> Encoder<'tcx> {
    fn typ(&self, op: &Operand<'tcx>) -> Check<Scalar> {
        Scalar::rust(self.tcx, op.ty(&self.body.local_decls, self.tcx))
    }

    fn argument(&self, p: Place<'tcx>) -> Check<Option<(usize, Input)>> {
        if (1..=self.body.arg_count).contains(&p.local.index()) {
            let ty = self.body.local_decls[p.local].ty;
            Ok(Some((p.local.index() - 1, Input::rust(self.tcx, ty)?)))
        } else {
            Ok(None)
        }
    }

    // No pointer arithmetic, local reference aliases or indirect stores.
    // A shared borrow may alias another shared borrow: independent arbitrary
    // contents overapproximate that case. Mutable inputs must be disjoint.
    fn address(&mut self, p: Place<'tcx>, writing: bool) -> Check<Address> {
        let Some((arg, input)) = self.argument(p)? else {
            if self.body.local_decls[p.local].ty.is_raw_ptr() {
                return Err("cannot access a metadata pointer as data".into());
            }
            return Ok(Address::Register(place(p)?));
        };
        if writing && input.access == Access::Shared {
            return Err("write through a shared borrow".into());
        }
        let fields = match (input.access, p.projection.as_slice()) {
            (Access::Value, fields) => fields,
            (_, [PlaceElem::Deref, fields @ ..]) => fields,
            _ => return Err("unsupported use of an input reference".into()),
        };
        let width = self.tcx.data_layout.pointer_size().bits() as u32;
        let len = match input.shape {
            Shape::Cell if fields.is_empty() => return Ok(Address::Register(local(p.local))),
            Shape::Cell => return Err("unsupported scalar projection".into()),
            Shape::Array(n) => mk_bit_vec(n, width),
            Shape::Slice => ident_var(&length(arg)),
        };
        if writing && input.access != Access::Unique {
            return Err("expected a mutable buffer input".into());
        }
        let index = match fields {
            [PlaceElem::Index(index)] => ident_var(&local(*index)),
            [PlaceElem::ConstantIndex { offset, from_end, .. }] => {
                let offset = mk_bit_vec(*offset, width);
                if *from_end { binary(Bin::BitSub, &len, &offset) } else { offset }
            }
            _ => return Err("unsupported MIR buffer projection".into()),
        };
        self.bounds
            .push(assertion("out-of-bounds MIR buffer access", binary(Bin::BitULt, &index, &len)));
        Ok(Address::Buffer(arg, input.element, index))
    }

    fn slice_len(&self, p: Place<'tcx>) -> Check<Expr> {
        let Some((i, Input { shape: Shape::Slice, .. })) = self.argument(p)? else {
            return Err("expected a direct slice argument".into());
        };
        Ok(ident_var(&length(i)))
    }

    fn store(&mut self, dest: Place<'tcx>, value: Expr) -> Check<Stmt> {
        Ok(match self.address(dest, true)? {
            Address::Register(name) => assign(name, value),
            Address::Buffer(n, element, i) => self.memory.write(n, element, i, value),
        })
    }

    fn operand(&mut self, op: &Operand<'tcx>) -> Check<Expr> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => match self.address(*p, false)? {
                Address::Register(id) => Ok(ident_var(&id)),
                Address::Buffer(n, _, index) => Ok(self.memory.read(n, &index)),
            },
            Operand::Constant(c) => {
                let bits = c
                    .const_
                    .try_eval_bits(self.tcx, self.body.typing_env(self.tcx))
                    .ok_or("could not evaluate MIR constant")?;
                Ok(self.typ(op)?.constant(bits))
            }
            _ => Err("unsupported MIR operand".into()),
        }
    }

    fn binary(&mut self, op: BinOp, lhs: &Operand<'tcx>, rhs: &Operand<'tcx>) -> Check<Expr> {
        let x = self.operand(lhs)?;
        let y = self.operand(rhs)?;
        let typ = self.typ(lhs)?;
        if matches!(op, BinOp::Div | BinOp::Rem) && !matches!(rhs, Operand::Constant(_)) {
            self.division_width.get_or_insert(typ.width()?);
        }
        let signed = typ.signed();
        let air = match op {
            BinOp::Eq => return Ok(mk_eq(&x, &y)),
            BinOp::Ne => return Ok(mk_not(&mk_eq(&x, &y))),
            _ if typ == Scalar::Bool => {
                return Ok(match op {
                    BinOp::BitXor => mk_xor(&x, &y),
                    BinOp::BitAnd => mk_and(&vec![x, y]),
                    BinOp::BitOr => mk_or(&vec![x, y]),
                    BinOp::Lt => mk_and(&vec![mk_not(&x), y]),
                    BinOp::Gt => mk_and(&vec![x, mk_not(&y)]),
                    BinOp::Le => mk_implies(&x, &y),
                    BinOp::Ge => mk_implies(&y, &x),
                    _ => return Err("unsupported boolean operation".into()),
                });
            }
            BinOp::Lt => {
                if signed {
                    Bin::BitSLt
                } else {
                    Bin::BitULt
                }
            }
            BinOp::Gt => {
                if signed {
                    Bin::BitSGt
                } else {
                    Bin::BitUGt
                }
            }
            BinOp::Le => {
                if signed {
                    Bin::BitSLe
                } else {
                    Bin::BitULe
                }
            }
            BinOp::Ge => {
                if signed {
                    Bin::BitSGe
                } else {
                    Bin::BitUGe
                }
            }
            BinOp::BitXor => Bin::BitXor,
            BinOp::BitAnd => Bin::BitAnd,
            BinOp::BitOr => Bin::BitOr,
            BinOp::Add => Bin::BitAdd,
            BinOp::Sub => Bin::BitSub,
            BinOp::Mul => Bin::BitMul,
            BinOp::Div => {
                if signed {
                    Bin::BitSDiv
                } else {
                    Bin::BitUDiv
                }
            }
            BinOp::Rem => {
                if signed {
                    Bin::BitSRem
                } else {
                    Bin::BitURem
                }
            }
            BinOp::Shl | BinOp::Shr => {
                let w = typ.width()?;
                let count = self.typ(rhs)?.cast(&y, w);
                // Rustc emits a separate Assert when overflow checks are enabled.
                let count = binary(Bin::BitAnd, &count, &mk_bit_vec(w - 1, w));
                let shift = if op == BinOp::Shl {
                    Bin::Shl
                } else if signed {
                    Bin::AShr
                } else {
                    Bin::LShr
                };
                return Ok(binary(shift, &x, &count));
            }
            _ => return Err(format!("unsupported MIR operation {op:?}")),
        };
        Ok(binary(air, &x, &y))
    }

    fn assignment(&mut self, dest: Place<'tcx>, value: &Rvalue<'tcx>) -> Check<Stmt> {
        let expr = match value {
            Rvalue::Aggregate(kind, args) if matches!(**kind, AggregateKind::Tuple) => {
                let dst = dest.as_local().ok_or("expected a flat tuple in MIR")?;
                let mut parts = Vec::new();
                for (i, op) in args.iter().enumerate() {
                    // Sequential field writes must simulate one aggregate assignment.
                    if op.place().is_some_and(|p| p.local == dst) {
                        return Err("overlapping tuple assignment".into());
                    }
                    parts.push(assign(field(dst, i), self.operand(op)?));
                }
                return Ok(block(parts));
            }
            // rustc materializes temporary fake pointers for bounds checks
            // on &mut [T]. They carry only the length and can only feed
            // PtrMetadata. In particular we never equate pointers by length.
            Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, p)
                if matches!(p.projection.as_slice(), [PlaceElem::Deref]) =>
            {
                let dst = dest.as_local().ok_or("indirect metadata destination")?;
                return Ok(assign(local(dst), self.slice_len(*p)?));
            }
            Rvalue::UnaryOp(UnOp::PtrMetadata, op) => {
                let p = op.place().ok_or("unsupported pointer metadata")?;
                let id = p.as_local().ok_or("unsupported metadata projection")?;
                if self.body.local_decls[id].ty.is_raw_ptr() {
                    ident_var(&local(id))
                } else {
                    self.slice_len(p)?
                }
            }
            Rvalue::Use(op, _) => self.operand(op)?,
            Rvalue::Cast(CastKind::IntToInt, op, ty) => {
                self.typ(op)?.cast(&self.operand(op)?, Scalar::rust(self.tcx, *ty)?.width()?)
            }
            Rvalue::UnaryOp(op, arg) => {
                let x = self.operand(arg)?;
                match op {
                    UnOp::Not if self.typ(arg)? == Scalar::Bool => mk_not(&x),
                    UnOp::Not => unary(Un::BitNot, &x),
                    UnOp::Neg => unary(Un::BitNeg, &x),
                    _ => return Err("unsupported MIR unary operation".into()),
                }
            }
            Rvalue::BinaryOp(op, args) => {
                let (x, y) = &**args;
                let op = match op {
                    BinOp::AddWithOverflow => Bin::BitAdd,
                    BinOp::SubWithOverflow => Bin::BitSub,
                    BinOp::MulWithOverflow => Bin::BitMul,
                    _ => {
                        let value = self.binary(*op, x, y)?;
                        return self.store(dest, value);
                    }
                };
                let dst = dest.as_local().ok_or("expected an overflow pair")?;
                if [x, y].iter().any(|p| p.place().is_some_and(|p| p.local == dst)) {
                    return Err("overlapping overflow pair".into());
                }
                let t = self.typ(x)?;
                let w = t.width()?;
                let wide = if op == Bin::BitMul { 2 * w } else { w + 1 };
                let x = self.operand(x)?;
                let y = self.operand(y)?;
                let low = binary(op.clone(), &x, &y);
                let exact = binary(op, &t.cast(&x, wide), &t.cast(&y, wide));
                let overflow = mk_not(&mk_eq(&exact, &t.cast(&low, wide)));
                return Ok(block(vec![
                    assign(field(dst, 0), low),
                    assign(field(dst, 1), overflow),
                ]));
            }
            _ => return Err("unsupported MIR rvalue".into()),
        };
        self.store(dest, expr)
    }

    fn terminator(
        &mut self,
        term: &TerminatorKind<'tcx>,
        work: &mut HashSet<BasicBlock>,
    ) -> Check<Stmt> {
        let mut edge = |bb, condition| {
            work.insert(bb);
            let flag = reached(bb);
            assign(flag.clone(), mk_or(&vec![ident_var(&flag), condition]))
        };
        match term {
            TerminatorKind::Goto { target } => Ok(edge(*target, mk_true())),
            TerminatorKind::SwitchInt { discr, targets } => {
                let typ = self.typ(discr)?;
                let value = self.operand(discr)?;
                let mut taken = vec![];
                let mut arms = vec![];
                for (n, bb) in targets.iter() {
                    let condition = mk_eq(&value, &typ.constant(n));
                    taken.push(condition.clone());
                    arms.push(edge(bb, condition));
                }
                arms.push(edge(targets.otherwise(), mk_not(&mk_or(&taken))));
                Ok(block(arms))
            }
            TerminatorKind::Assert { cond, expected, target, .. } => {
                let value = self.operand(cond)?;
                Ok(block(vec![
                    assertion(
                        "executable MIR can panic",
                        if *expected { value } else { mk_not(&value) },
                    ),
                    edge(*target, mk_true()),
                ]))
            }
            TerminatorKind::Return if self.body.return_ty().is_unit() => Ok(block(vec![])),
            TerminatorKind::Return => Ok(assertion(
                "SST and executable MIR return different values",
                match self.body.return_ty().kind() {
                    TyKind::Tuple(fields) => mk_and(
                        &(0..fields.len())
                            .map(|i| {
                                mk_eq(&ident_var(&result(i)), &ident_var(&field(RETURN_PLACE, i)))
                            })
                            .collect::<Vec<_>>(),
                    ),
                    _ => mk_eq(&ident_var(&result(0)), &ident_var(&local(RETURN_PLACE))),
                },
            )),
            TerminatorKind::Unreachable => Ok(assertion("reached unreachable MIR", mk_false())),
            _ => Err("unsupported MIR control flow in translation check".into()),
        }
    }
}

pub(super) fn encode<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'tcx Body<'tcx>,
    model: &Model,
    decls: &mut Vec<Decl>,
) -> Check<(Stmt, Option<u32>)> {
    let mut encoder =
        Encoder { tcx, body, bounds: Vec::new(), memory: Memory::new("mir"), division_width: None };
    let word_bits = tcx.data_layout.pointer_size().bits() as u32;
    let mut program = vec![];
    let output = match body.return_ty().kind() {
        TyKind::Tuple(fields) if fields.len() != 1 => {
            fields.iter().map(|ty| Scalar::rust(tcx, ty)).collect::<Check<Vec<_>>>()?
        }
        _ => vec![Scalar::rust(tcx, body.return_ty())?],
    };
    if body.arg_count != model.inputs.len() || output != model.output {
        return Err("function signature changed after erasure".into());
    }
    for (id, decl) in body.local_decls.iter_enumerated() {
        if (1..=body.arg_count).contains(&id.index()) {
            continue;
        }
        match decl.ty.kind() {
            TyKind::Tuple(fields) if fields.len() != 1 => {
                for (i, ty) in fields.iter().enumerate() {
                    decls.push(var(field(id, i), Scalar::rust(tcx, ty)?));
                }
            }
            TyKind::RawPtr(inner, _) if matches!(inner.kind(), TyKind::Slice(_)) => {
                decls.push(var(local(id), Scalar::Unsigned(word_bits)));
            }
            _ => decls.push(var(local(id), Scalar::rust(tcx, decl.ty)?)),
        }
    }
    for (n, arg) in body.args_iter().enumerate() {
        if Input::rust(tcx, body.local_decls[arg].ty)? != model.inputs[n] {
            return Err(format!("type of argument {} changed after erasure", n + 1));
        }
        if model.inputs[n].shape == Shape::Cell {
            decls.push(var(local(arg), model.inputs[n].element));
            program.push(assign(local(arg), ident_var(&input(n))));
        }
    }
    for id in body.basic_blocks.indices() {
        decls.push(var(reached(id), Scalar::Bool));
        program.push(assign(reached(id), mk_const_bool(id == START_BLOCK)));
    }
    let mut work = HashSet::from([START_BLOCK]);
    for (id, data) in traversal::reverse_postorder(body) {
        if !work.remove(&id) {
            continue; // cleanup after a panic: ruled out at the source of the edge
        }
        let mut items = vec![];
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::Assign(pair) => {
                    let assign = encoder.assignment(pair.0, &pair.1)?;
                    items.append(&mut encoder.bounds);
                    items.push(assign);
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop
                | StatementKind::Coverage(_) => {}
                _ => return Err("unsupported MIR statement".into()),
            }
        }
        let term = encoder.terminator(&data.terminator().kind, &mut work)?;
        items.append(&mut encoder.bounds);
        items.push(term);
        program.push(branch(ident_var(&reached(id)), block(items), block(vec![])));
    }
    if !work.is_empty() {
        return Err("MIR cycle or unvisited edge".into());
    }
    for &(i, ref expected) in &model.effects {
        let actual = match model.inputs[i].shape {
            Shape::Cell => ident_var(&local(Local::from_usize(i + 1))),
            Shape::Array(_) | Shape::Slice => encoder.memory.read(i, &ident_var(&probe(i))),
        };
        program.push(assertion(
            &format!("different final contents of argument {}", i + 1),
            mk_eq(expected, &actual),
        ));
    }
    let mut init = Vec::new();
    encoder.memory.setup(word_bits, decls, &mut init);
    init.extend(program);
    Ok((block(init), encoder.division_width))
}
