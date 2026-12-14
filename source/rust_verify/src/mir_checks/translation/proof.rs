//! The reference side uses Verus's own bit-vector lowering, before polymorphic
//! boxing. An assert or proof-only assume is not a premise of equivalence.

use super::memory::Memory;
use super::{
    Access, Builtins, Check, Input, Model, Scalar, Shape, assertion, assign, block, branch, input,
    length, length_var, probe, result, var,
};
use air::ast::{BinaryOp as Bin, DeclX, Expr, ExprX, Stmt, StmtX};
use air::ast_util::{bv_typ, ident_var, mk_and, mk_bit_vec, mk_false};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use vir::ast::{
    ArchWordBits, Dt, IntRange, Mode, Primitive, SpannedTyped, Typ, TypDecoration, TypX, UnaryOp,
    VarIdent,
};
use vir::bitvector_to_air::MachineEncoder;
use vir::context::Ctx;
use vir::def::suffix_local_unique_id as name;
use vir::sst::{BinaryOp, CallFun, CallTarget, Exp, ExpX, FunctionSst, LocalDeclKind, Stm, StmX};

const EXIT: &str = "check%exit";

struct Encoder<'a> {
    ctx: &'a Ctx,
    word_bits: u32,
    machine: MachineEncoder,
    output: &'a [Typ],
    builtins: &'a Builtins,
    proof_integers: HashSet<VarIdent>,
    arguments: HashMap<VarIdent, (usize, Input)>,
    memory: Memory,
}

// Project only constructors, distributing the projection through lets and
// conditionals. Preserve binding scopes and use the *named* positional field.
fn component(exp: &Exp, types: &[Typ], index: usize) -> Check<Exp> {
    let project = |x| component(x, types, index);
    let node = match &exp.x {
        ExpX::Ctor(Dt::Tuple(n), _, fields) if *n == types.len() && *n == fields.len() => {
            let field = vir::def::positional_field_ident(index);
            return fields
                .iter()
                .find(|f| f.name == field)
                .map(|f| f.a.clone())
                .ok_or("missing tuple field in SST".into());
        }
        ExpX::Bind(bnd, x) => ExpX::Bind(bnd.clone(), project(x)?),
        ExpX::If(c, a, b) => ExpX::If(c.clone(), project(a)?, project(b)?),
        _ => return Err("expected a flat tuple constructor in SST".into()),
    };
    Ok(SpannedTyped::new(&exp.span, &types[index], node))
}

impl Encoder<'_> {
    fn scalar(&self, typ: &Typ) -> Check<Scalar> {
        match &**typ {
            TypX::Bool => Ok(Scalar::Bool),
            TypX::Int(IntRange::U(n)) => Ok(Scalar::Unsigned(*n)),
            TypX::Int(IntRange::I(n)) => Ok(Scalar::Signed(*n)),
            TypX::Int(IntRange::USize) => Ok(Scalar::Unsigned(self.word_bits)),
            TypX::Int(IntRange::ISize) => Ok(Scalar::Signed(self.word_bits)),
            _ => Err("expected machine integer or bool in SST".into()),
        }
    }

    fn input(&self, typ: &Typ) -> Check<Input> {
        let (access, ty) = match &**typ {
            TypX::Decorate(TypDecoration::Ref, None, inner) => (Access::Shared, inner),
            TypX::MutRef(inner) => (Access::Unique, inner),
            _ => (Access::Value, typ),
        };
        let (shape, item) = match &**ty {
            TypX::Primitive(Primitive::Array, args) => {
                let [item, n] = args.as_slice() else { return Err("invalid array".into()) };
                let TypX::ConstInt(n) = &**n else { return Err("nonconstant array length".into()) };
                let len = n.try_into().map_err(|_| "expected concrete array length")?;
                (Shape::Array(len), item)
            }
            TypX::Primitive(Primitive::Slice, args) if access != Access::Value => {
                let [item] = args.as_slice() else { return Err("invalid slice".into()) };
                (Shape::Slice, item)
            }
            _ => (Shape::Cell, ty),
        };
        Ok(Input { access, shape, element: self.scalar(item)? })
    }

    fn argument(&self, exp: &Exp) -> Check<(usize, Input)> {
        let exp = match &exp.x {
            ExpX::Unary(UnaryOp::MutRefCurrent, inner) => inner,
            _ => exp,
        };
        match &exp.x {
            ExpX::Var(id) | ExpX::VarLoc(id) if self.arguments.contains_key(id) => {
                Ok(self.arguments[id])
            }
            _ => Err("expected a direct input borrow".into()),
        }
    }

    fn slice(&self, exp: &Exp) -> Check<usize> {
        let (i, arg) = self.argument(exp)?;
        if arg.shape != Shape::Slice {
            return Err("expected a direct input slice".into());
        }
        Ok(i)
    }

    // Read the value *now*, not the prophecy for the eventual returned
    // borrow. A reference never becomes a number; it must be dereferenced.
    fn normalize(&self, exp: &Exp) -> Check<Exp> {
        vir::map_exp_visitor_result(exp, &mut |e| {
            let node = match &e.x {
                ExpX::Var(id) if self.proof_integers.contains(id) => {
                    return Err(vir::messages::error(
                        &e.span,
                        "proof integer in executable expression",
                    ));
                }
                ExpX::Unary(UnaryOp::MutRefCurrent, inner) => {
                    let ExpX::Var(id) = &inner.x else {
                        return Err(vir::messages::error(&e.span, "indirect mutable borrow"));
                    };
                    if !self.arguments.get(id).is_some_and(|(_, a)| a.access == Access::Unique) {
                        return Err(vir::messages::error(&e.span, "unknown mutable borrow"));
                    }
                    ExpX::Var(id.clone())
                }
                ExpX::Var(id)
                    if self.arguments.get(id).is_some_and(|(_, a)| a.access == Access::Shared) =>
                {
                    if let TypX::Decorate(TypDecoration::Ref, None, inner) = &*e.typ {
                        return Ok(SpannedTyped::new(&e.span, inner, e.x.clone()));
                    }
                    return Ok(e.clone());
                }
                ExpX::Call(CallFun::Fun(fun, None), _, args)
                    if args.len() == 1
                        && self.builtins.slice_len.as_ref().is_some_and(|p| {
                            *fun == vir::def::autospec_return_clause_spec_fn_name(p)
                                || *fun == vir::def::fn_slice_len()
                        }) =>
                {
                    let n =
                        self.slice(&args[0]).map_err(|why| vir::messages::error(&e.span, why))?;
                    ExpX::Var(length_var(n))
                }
                _ => return Ok(e.clone()),
            };
            Ok(SpannedTyped::new(&e.span, &e.typ, node))
        })
        .map_err(|err| err.note.clone())
    }

    fn bits(&mut self, exp: &Exp, typ: &Typ) -> Check<(Expr, Expr)> {
        let value = self.normalize(exp)?;
        let (bits, fits) =
            self.machine.encode(self.ctx, &value, typ).map_err(|e| e.note.clone())?;
        Ok((self.memory.loads(&bits), self.memory.loads(&fits)))
    }

    fn boolean(&mut self, exp: &Exp) -> Check<Expr> {
        if self.scalar(&exp.typ)? != Scalar::Bool {
            return Err("expected boolean condition".into());
        }
        Ok(self.bits(exp, &exp.typ)?.0)
    }

    fn store(&mut self, dest: air::ast::Ident, typ: &Typ, value: &Exp) -> Check<Stmt> {
        self.scalar(typ)?;
        let (bits, fits) = self.bits(value, typ)?;
        Ok(block(vec![
            assertion("SST value does not fit its destination", fits),
            assign(dest, bits),
        ]))
    }

    fn write(&mut self, dest: &Exp, value: &Exp) -> Check<Stmt> {
        match &dest.x {
            ExpX::VarLoc(local) if self.proof_integers.contains(local) => Ok(block(vec![])),
            ExpX::VarLoc(local) => self.store(name(local), &dest.typ, value),
            ExpX::Unary(UnaryOp::MutRefCurrent, base) => {
                let ExpX::VarLoc(id) = &base.x else {
                    return Err("indirect mutable destination".into());
                };
                let (_, arg) = self.argument(base)?;
                if arg.access != Access::Unique || arg.shape != Shape::Cell {
                    return Err("expected a writable scalar".into());
                }
                self.store(name(id), &dest.typ, value)
            }
            ExpX::Binary(BinaryOp::Index(_), base, index) => {
                let (i, arg) = self.argument(base)?;
                if arg.access != Access::Unique
                    || arg.shape == Shape::Cell
                    || !matches!(*index.typ, TypX::Int(IntRange::USize))
                {
                    return Err("expected direct indexing of a mutable buffer".into());
                }
                let (key, fits_index) = self.bits(index, &index.typ)?;
                let (bits, fits_value) = self.bits(value, &dest.typ)?;
                Ok(block(vec![
                    assertion(
                        "invalid SST buffer assignment",
                        mk_and(&vec![fits_index, fits_value]),
                    ),
                    self.memory.write(i, arg.element, key, bits),
                ]))
            }
            _ => Err("unsupported SST destination".into()),
        }
    }

    fn statement(&mut self, stm: &Stm) -> Check<Stmt> {
        match &stm.x {
            StmX::Block(items) => {
                Ok(block(items.iter().map(|item| self.statement(item)).collect::<Check<_>>()?))
            }
            StmX::If(cond, yes, no) => {
                let no = match no {
                    Some(arm) => self.statement(arm)?,
                    None => block(vec![]),
                };
                Ok(branch(self.boolean(cond)?, self.statement(yes)?, no))
            }
            StmX::Return { ret_exp, .. } => {
                let [value] = ret_exp.as_slice() else {
                    return Err("expected one return value".into());
                };
                let mut out = Vec::new();
                for (i, typ) in self.output.iter().enumerate() {
                    let x = if self.output.len() == 1 {
                        value.clone()
                    } else {
                        component(value, self.output, i)?
                    };
                    out.push(self.store(result(i), typ, &x)?);
                }
                out.push(Arc::new(StmtX::Break(Arc::new(EXIT.into()))));
                Ok(block(out))
            }
            // Proof-only calls cannot mutate these scalar exec locals. Do not
            // assume a lemma's postcondition or import its broadcast group.
            StmX::Call { mode: Mode::Proof, dest, body: None, .. } if dest.is_empty() => {
                Ok(block(vec![]))
            }
            StmX::Call {
                fun: CallTarget::Fun(fun),
                mode: Mode::Exec,
                args,
                dest,
                body: None,
                ..
            } if args.len() == 1 && dest.len() == 1 => {
                let dst = &dest[0].dest;
                let ExpX::VarLoc(id) = &dst.x else {
                    return Err("indirect builtin destination".into());
                };
                if self.builtins.slice_len.as_ref() == Some(&fun.path) {
                    let i = self.slice(&args[0])?;
                    return Ok(assign(name(id), ident_var(&length(i))));
                }
                // Only rustc's From between primitive integers. store
                // separately proves that the conversion is lossless.
                if self.builtins.from.as_ref() == Some(&fun.path)
                    && self.scalar(&args[0].typ)? != Scalar::Bool
                    && self.scalar(&dst.typ)? != Scalar::Bool
                {
                    return self.store(name(id), &dst.typ, &args[0]);
                }
                Err("unsupported SST call in translation check".into())
            }
            StmX::Fuel(..) => Ok(block(vec![])),
            StmX::Assign { lhs, rhs } => {
                let dest = match &lhs.dest.x {
                    ExpX::Loc(inner) => inner,
                    _ => &lhs.dest,
                };
                self.write(dest, rhs)
            }
            StmX::Assert(..)
            | StmX::Assume(_)
            | StmX::AssertBitVector { .. }
            | StmX::AssertCompute(..)
            | StmX::AssertQuery { .. }
            | StmX::DeadEnd(_) => Ok(block(vec![])),
            _ => Err("unsupported SST statement in translation check".into()),
        }
    }
}

pub(super) fn encode(
    ctx: &Ctx,
    word_bits: u32,
    func: &FunctionSst,
    builtins: &Builtins,
) -> Check<Model> {
    if let ArchWordBits::Exactly(n) = ctx.global.arch
        && n != word_bits
    {
        return Err("Verus word size does not match rustc target".into());
    }
    let f = &func.x;
    let [ret] = f.inner_ret.as_slice() else {
        return Err("expected one return value".into());
    };
    if f.mode != Mode::Exec || !f.typ_params.is_empty() || f.attrs.is_async || f.has.is_recursive {
        return Err("expected a monomorphic, nonrecursive exec function".into());
    }
    let code = f.exec_proof_check.as_ref().ok_or("missing verification body")?;
    let components = match &*ret.x.typ {
        TypX::Datatype(Dt::Tuple(n), fields, _) if *n != 1 && *n == fields.len() => {
            fields.as_slice()
        }
        _ => std::slice::from_ref(&ret.x.typ),
    };
    let mut encoder = Encoder {
        ctx,
        word_bits,
        machine: MachineEncoder::new(word_bits),
        output: components,
        builtins,
        proof_integers: HashSet::new(),
        arguments: HashMap::new(),
        memory: Memory::new("sst"),
    };
    let output: Vec<_> = components.iter().map(|t| encoder.scalar(t)).collect::<Check<_>>()?;
    let mut decls: Vec<_> = output.iter().enumerate().map(|(i, &ty)| var(result(i), ty)).collect();
    let mut inputs = vec![];
    let mut init = vec![];
    let mut premises = vec![];
    let mut params = HashSet::new();
    for d in code.local_decls.iter() {
        // Int and nat cannot exist at run time. Ignore their definitions
        // only if the executable slice never reads them.
        if matches!(&*d.typ, TypX::Int(IntRange::Int | IntRange::Nat)) {
            encoder.proof_integers.insert(d.ident.clone());
        } else if !matches!(d.kind, LocalDeclKind::Return | LocalDeclKind::Param { .. }) {
            decls.push(var(name(&d.ident), encoder.scalar(&d.typ)?));
        }
    }
    for (i, param) in f.pars.iter().enumerate() {
        if param.x.mode != Mode::Exec {
            return Err("ghost parameters are not supported".into());
        }
        let arg = encoder.input(&param.x.typ)?;
        inputs.push(arg);
        let id = &param.x.name;
        encoder.arguments.insert(id.clone(), (i, arg));
        params.insert(name(id));
        match arg.shape {
            Shape::Cell => {
                decls.push(Arc::new(DeclX::Const(input(i), arg.element.typ())));
                decls.push(var(name(id), arg.element));
                init.push(assign(name(id), ident_var(&input(i))));
            }
            Shape::Array(_) | Shape::Slice => {
                let domain = Arc::new(vec![bv_typ(word_bits)]);
                decls.push(Arc::new(DeclX::Fun(input(i), domain, arg.element.typ())));
                encoder.machine.bind_array(id.clone(), input(i));
                if arg.access == Access::Unique {
                    decls.push(Arc::new(DeclX::Const(probe(i), bv_typ(word_bits))));
                }
                if arg.shape == Shape::Slice {
                    params.insert(length(i));
                    decls.push(Arc::new(DeclX::Const(length(i), bv_typ(word_bits))));
                    // A valid slice spans at most isize::MAX bytes.
                    let bytes = match arg.element {
                        Scalar::Bool => 1,
                        Scalar::Unsigned(w) | Scalar::Signed(w) => u128::from(w / 8),
                    };
                    let limit = ((1u128 << (word_bits - 1)) - 1) / bytes;
                    premises.push(Arc::new(ExprX::Binary(
                        Bin::BitULe,
                        ident_var(&length(i)),
                        mk_bit_vec(limit, word_bits),
                    )));
                }
            }
        }
    }
    for req in code.reqs.iter() {
        premises.push(encoder.boolean(req)?);
    }
    let pre = (!premises.is_empty()).then(|| mk_and(&premises));
    if encoder.machine.variables().iter().any(|(id, _)| !params.contains(id)) {
        return Err("non-input variable in precondition".into());
    }
    let body = Arc::new(StmtX::Breakable(
        Arc::new(EXIT.into()),
        block(vec![
            encoder.statement(&code.body)?,
            assertion("SST reached the end without a result", mk_false()),
        ]),
    ));
    encoder.memory.setup(word_bits, &mut decls, &mut init);
    let mut effects = vec![];
    for (i, arg) in inputs.iter().enumerate() {
        if arg.access == Access::Unique {
            let value = match arg.shape {
                Shape::Cell => ident_var(&name(&f.pars[i].x.name)),
                Shape::Array(_) | Shape::Slice => encoder.memory.read(i, &ident_var(&probe(i))),
            };
            effects.push((i, value));
        }
    }
    if effects.is_empty() && output.is_empty() {
        return Err("expected a result or mutable argument".into());
    }
    let mut locals: HashSet<_> = code.local_decls.iter().map(|d| name(&d.ident)).collect();
    for (id, typ) in encoder.machine.variables() {
        if !params.contains(id) && locals.insert(id.clone()) {
            decls.push(Arc::new(DeclX::Const(id.clone(), typ.clone())));
        }
    }
    Ok(Model { inputs, output, effects, decls, init, pre, body })
}
