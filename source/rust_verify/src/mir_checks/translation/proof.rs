//! The reference side uses Verus's own bit-vector lowering, before polymorphic
//! boxing. An assert or proof-only assume is not a premise of equivalence.

use super::{Check, Input, Model, Scalar, assertion, assign, block, branch, input, result, var};
use air::ast::{DeclX, Expr, Stmt, StmtX};
use air::ast_util::{ident_var, mk_and, mk_false};
use std::collections::HashSet;
use std::sync::Arc;
use vir::ast::{ArchWordBits, Dt, IntRange, Mode, Primitive, SpannedTyped, Typ, TypX};
use vir::bitvector_to_air::MachineEncoder;
use vir::context::Ctx;
use vir::def::suffix_local_unique_id as name;
use vir::sst::{Exp, ExpX, FunctionSst, LocalDeclKind, Stm, StmX};

const EXIT: &str = "check%exit";

struct Encoder<'a> {
    ctx: &'a Ctx,
    word_bits: u32,
    machine: MachineEncoder,
    output: &'a [Typ],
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
        if let TypX::Primitive(Primitive::Array, args) = &**typ
            && let [item, n] = args.as_slice()
            && let TypX::ConstInt(n) = &**n
        {
            let len = n.try_into().map_err(|_| "expected concrete array length")?;
            return Ok(Input::Array { element: self.scalar(item)?, len });
        }
        Ok(Input::Scalar(self.scalar(typ)?))
    }

    fn boolean(&mut self, exp: &Exp) -> Check<Expr> {
        if self.scalar(&exp.typ)? != Scalar::Bool {
            return Err("expected boolean condition".into());
        }
        self.machine.encode(self.ctx, exp, &exp.typ).map(|(e, _)| e).map_err(|e| e.note.clone())
    }

    fn store(&mut self, dest: air::ast::Ident, typ: &Typ, value: &Exp) -> Check<Stmt> {
        let (bits, fits) = self.machine.encode(self.ctx, value, typ).map_err(|e| e.note.clone())?;
        Ok(block(vec![
            assertion("SST value does not fit its destination", fits),
            assign(dest, bits),
        ]))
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
            StmX::Fuel(..) => Ok(block(vec![])),
            StmX::Assign { lhs, rhs } => {
                let dest = match &lhs.dest.x {
                    ExpX::Loc(inner) => inner,
                    _ => &lhs.dest,
                };
                let ExpX::VarLoc(local) = &dest.x else {
                    return Err("expected a scalar destination".into());
                };
                self.store(name(local), &dest.typ, rhs)
            }
            StmX::Assert(..)
            | StmX::Assume(_)
            | StmX::AssertBitVector { .. }
            | StmX::AssertCompute(..)
            | StmX::AssertQuery { .. }
            | StmX::DeadEnd(_) => Ok(block(vec![])),
            _ => Err("unsupported SST statement (expected loop-free scalar code)".into()),
        }
    }
}

pub(super) fn encode(ctx: &Ctx, word_bits: u32, func: &FunctionSst) -> Check<Model> {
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
        TypX::Datatype(Dt::Tuple(n), fields, _) if *n >= 2 && *n == fields.len() => {
            fields.as_slice()
        }
        _ => std::slice::from_ref(&ret.x.typ),
    };
    let mut encoder =
        Encoder { ctx, word_bits, machine: MachineEncoder::new(word_bits), output: components };
    let output: Vec<_> = components.iter().map(|t| encoder.scalar(t)).collect::<Check<_>>()?;
    let mut decls: Vec<_> = output.iter().enumerate().map(|(i, &ty)| var(result(i), ty)).collect();
    let mut inputs = vec![];
    let mut init = vec![];
    for d in code.local_decls.iter() {
        if matches!(d.kind, LocalDeclKind::Return) {
            continue; // The return expressions write the component registers directly.
        }
        if matches!(d.kind, LocalDeclKind::Param { mutable: false })
            && matches!(encoder.input(&d.typ)?, Input::Array { .. })
        {
            continue;
        }
        decls.push(var(name(&d.ident), encoder.scalar(&d.typ)?));
    }
    for (i, param) in f.pars.iter().enumerate() {
        if param.x.mode != Mode::Exec {
            return Err("ghost parameters are not supported".into());
        }
        let shape = encoder.input(&param.x.typ)?;
        inputs.push(shape);
        match shape {
            Input::Scalar(scalar) => {
                decls.push(Arc::new(DeclX::Const(input(i), scalar.typ())));
                init.push(assign(name(&param.x.name), ident_var(&input(i))));
            }
            Input::Array { element, .. } => {
                let domain = Arc::new(vec![air::ast_util::bv_typ(word_bits)]);
                decls.push(Arc::new(DeclX::Fun(input(i), domain, element.typ())));
                encoder.machine.bind_array(param.x.name.clone(), input(i));
            }
        }
    }
    let pre = if code.reqs.is_empty() {
        None
    } else {
        Some(mk_and(&code.reqs.iter().map(|e| encoder.boolean(e)).collect::<Check<_>>()?))
    };
    let params: HashSet<_> = f.pars.iter().map(|p| name(&p.x.name)).collect();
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
    let mut locals: HashSet<_> = code.local_decls.iter().map(|d| name(&d.ident)).collect();
    for (id, typ) in encoder.machine.variables() {
        if locals.insert(id.clone()) {
            decls.push(Arc::new(DeclX::Const(id.clone(), typ.clone())));
        }
    }
    Ok(Model { inputs, output, decls, init, pre, body })
}
