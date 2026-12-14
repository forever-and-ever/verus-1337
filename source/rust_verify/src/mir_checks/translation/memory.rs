//! A loop-free execution makes only finitely many writes, even to a
//! variable-length slice. Record their actual addresses and values at the
//! point of execution. Forward reads from the latest executed matching store.
//! Two final buffers agree iff they agree at one *arbitrary* probe index.

use super::{Scalar, assign, block, input, var};
use air::ast::{Decl, Expr, ExprX, Ident, Stmt};
use air::ast_util::{ident_apply, ident_var, mk_and, mk_eq, mk_false, mk_ite, mk_true};
use std::sync::Arc;

struct Write {
    buffer: Ident,
    executed: Ident,
    index: Ident,
    value: Ident,
    element: Scalar,
}

pub(super) struct Memory {
    side: &'static str,
    writes: Vec<Write>,
}

impl Memory {
    pub fn new(side: &'static str) -> Self {
        Self { side, writes: vec![] }
    }

    pub fn write(&mut self, buffer: usize, element: Scalar, index: Expr, value: Expr) -> Stmt {
        let reg = |kind| Arc::new(format!("{}%write{}%{kind}", self.side, self.writes.len()));
        let w = Write {
            buffer: input(buffer),
            executed: reg("executed"),
            index: reg("index"),
            value: reg("value"),
            element,
        };
        let code = block(vec![
            assign(w.index.clone(), index),
            assign(w.value.clone(), value),
            assign(w.executed.clone(), mk_true()),
        ]);
        self.writes.push(w);
        code
    }

    pub fn setup(&self, bits: u32, decls: &mut Vec<Decl>, init: &mut Vec<Stmt>) {
        for w in &self.writes {
            decls.push(var(w.executed.clone(), Scalar::Bool));
            decls.push(var(w.index.clone(), Scalar::Unsigned(bits)));
            decls.push(var(w.value.clone(), w.element));
            init.push(assign(w.executed.clone(), mk_false()));
        }
    }

    fn forward(&self, buffer: &Ident, index: &Expr, initial: &Expr) -> Expr {
        let mut result = initial.clone();
        for w in self.writes.iter().filter(|w| &w.buffer == buffer) {
            let hit = mk_and(&vec![ident_var(&w.executed), mk_eq(&ident_var(&w.index), index)]);
            result = mk_ite(&hit, &ident_var(&w.value), &result);
        }
        result
    }

    pub fn read(&self, arg: usize, index: &Expr) -> Expr {
        let buffer = input(arg);
        self.forward(&buffer, index, &ident_apply(&buffer, &vec![index.clone()]))
    }

    /// The SST bit-vector encoder emits applications of the input function.
    /// Rewrite bottom-up: the address may itself contain a load.
    pub fn loads(&self, expr: &Expr) -> Expr {
        if self.writes.is_empty() {
            return expr.clone();
        }
        air::map_expr_visitor(expr, &mut |e| match &**e {
            ExprX::Apply(id, args) if args.len() == 1 => self.forward(id, &args[0], e),
            _ => e.clone(),
        })
    }
}
