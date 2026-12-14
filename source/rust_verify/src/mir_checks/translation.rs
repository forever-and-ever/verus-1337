//! Translation validation, not a second source-level specification.
//!
//! Capture the actual statements feeding Verus's proof engine (SST). After
//! erasure, independently lower rustc MIR for the same path. Execute both in
//! one fresh AIR query, universally quantified over the same input bits. No
//! library axioms, proven postconditions, proof assumptions or path samples.

mod executable;
mod proof;

use crate::config::ArgsX;
use crate::verifier::Verifier;
use air::ast::{BinaryOp, Decl, DeclX, Expr, ExprX, Ident, Query, QueryX, Stmt, StmtX, Typ};
use air::ast_util::{bool_typ, bv_typ, mk_not};
use air::context::{Context, SmtSolver, ValidityResult};
use air::messages::{AirMessageInterface, MessageInterface, MessageLevel, Reporter};
use air::query_result_observer::{CheckValidResult, QueryResultObserver};
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::DefId;
use std::any::Any;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::{Arc, Mutex};
use vir::ast::Fun;
use vir::context::Ctx;
use vir::sst::KrateSst;

type Check<T> = Result<T, String>;

#[derive(Default, Clone)]
pub(crate) struct Subjects(Arc<[Subject]>);

struct Subject {
    path: String,
    fun: Fun,
    word_bits: u32,
    model: Mutex<Option<Check<Model>>>,
}

impl Subjects {
    pub(crate) fn new(tcx: TyCtxt<'_>, paths: &[String], local: &HashMap<Fun, String>) -> Self {
        let word_bits = tcx.data_layout.pointer_size().bits() as u32;
        Self(
            local
                .iter()
                .filter(|(_, path)| paths.contains(path))
                .map(|(fun, path)| Subject {
                    path: path.clone(),
                    fun: fun.clone(),
                    word_bits,
                    model: Mutex::new(None),
                })
                .collect(),
        )
    }

    // Buckets may run concurrently. Only the defining bucket has the body.
    pub(crate) fn capture(&self, ctx: &Ctx, krate: &KrateSst, bucket: &HashSet<Fun>) {
        for subject in self.0.iter().filter(|s| bucket.contains(&s.fun)) {
            if let Some(f) = krate.functions.iter().find(|f| f.x.name == subject.fun) {
                subject
                    .model
                    .lock()
                    .expect("SST capture failed")
                    .get_or_insert_with(|| proof::encode(ctx, subject.word_bits, f));
            }
        }
    }

    pub(super) fn check(&self, args: &ArgsX, tcx: TyCtxt<'_>, id: DefId, path: &str) -> Check<()> {
        let mut found = self.0.iter().filter(|s| s.path == path);
        let (Some(subject), None) = (found.next(), found.next()) else {
            return Err("expected one local Verus function with this path".into());
        };
        let guard = subject.model.lock().map_err(|_| "SST capture failed")?;
        let model = guard
            .as_ref()
            .ok_or("function was not lowered for verification")?
            .as_ref()
            .map_err(Clone::clone)?;
        if subject.word_bits != tcx.data_layout.pointer_size().bits() as u32 {
            return Err("word size changed after erasure".into());
        }
        let mut decls = model.decls.clone();
        let executable = executable::encode(tcx, tcx.optimized_mir(id), model, &mut decls)?;
        let message = Arc::new(AirMessageInterface {});
        let local = Arc::new(decls);
        let query = |assertion: Stmt| Arc::new(QueryX { local: local.clone(), assertion });
        let check = |query: Query| {
            let mut ctx = Context::new(message.clone(), args.solver);
            ctx.require_decision();
            // Neither the bit-vector operations nor immutable array selectors
            // need quantifier heuristics.
            if args.solver == SmtSolver::Cvc5 {
                ctx.set_solver_option("air_recommended_options", "true");
            }
            Verifier::check_solver_version(&mut ctx, args);
            Verifier::set_rlimit(&mut ctx, args.rlimit);
            let witness = Rc::new(RefCell::new(Inputs { arity: model.inputs.len(), bits: None }));
            ctx.set_observers(None, Some(witness.clone()));
            let result = ctx.check_valid(&*message, &Reporter {}, &query, Default::default());
            match result {
                ValidityResult::Valid(_) => Ok(None),
                ValidityResult::Invalid(Some(_), Some(msg), _) => {
                    let mut why = message.get_note(&msg).to_owned();
                    if let Some(bits) = &witness.borrow().bits
                        && !bits.is_empty()
                    {
                        why.push_str(&format!("; input bits: {}", bits.join(", ")));
                    }
                    Ok(Some(why))
                }
                ValidityResult::Invalid(..) => {
                    Err("solver returned no counterexample model".into())
                }
                ValidityResult::Canceled => {
                    Err("translation solver did not decide the query".into())
                }
                ValidityResult::TypeError(e) | ValidityResult::UnexpectedOutput(e) => Err(e),
            }
        };
        let mut program = model.init.clone();
        if let Some(pre) = &model.pre {
            let mut witness = program.clone();
            witness.push(assertion("inhabited domain", mk_not(pre)));
            if check(query(block(witness)))?.is_none() {
                return Err("empty input domain".into());
            }
            program.push(Arc::new(StmtX::Assume(pre.clone())));
        }
        program.push(model.body.clone());
        program.push(executable);
        let exact = query(block(program));
        if let Some(stronger) = abstract_words(&exact, subject.word_bits)
            && let Ok(None) = check(stronger)
        {
            return Ok(());
        }
        match check(exact)? {
            Some(why) => Err(why),
            None => Ok(()),
        }
    }
}

/// Multiplication/division at full word width can exhaust a solver even
/// when both sides perform exactly the same operations. Try proving the
/// relation for *every* interpretation of each operator first. The actual
/// operator is one such interpretation. AIR checks the word signatures; a
/// width mismatch or a spurious counterexample falls back to the exact query.
/// Never use this generalization to establish an inhabited input domain.
fn abstract_words(query: &Query, bits: u32) -> Option<Query> {
    let mut names = BTreeSet::new();
    let mut symbolic_divisor = false;
    let assertion = air::rewrite_exprs(&query.assertion, &mut |expr| {
        let ExprX::Binary(op, x, y) = &**expr else { return expr.clone() };
        let name = match op {
            BinaryOp::BitMul => "check%mul",
            BinaryOp::BitUDiv => "check%udiv",
            BinaryOp::BitURem => "check%urem",
            BinaryOp::BitSDiv => "check%sdiv",
            BinaryOp::BitSRem => "check%srem",
            _ => return expr.clone(),
        };
        if *op != BinaryOp::BitMul && !matches!(&**y, ExprX::Const(_)) {
            symbolic_divisor = true;
        }
        names.insert(name);
        Arc::new(ExprX::Apply(Arc::new(name.into()), Arc::new(vec![x.clone(), y.clone()])))
    });
    if !symbolic_divisor {
        return None;
    }
    let mut local = query.local.as_ref().clone();
    let domain = Arc::new(vec![bv_typ(bits); 2]);
    for name in names {
        local.push(Arc::new(DeclX::Fun(Arc::new(name.into()), domain.clone(), bv_typ(bits))));
    }
    Some(Arc::new(QueryX { local: Arc::new(local), assertion }))
}

struct Inputs {
    arity: usize,
    bits: Option<Vec<String>>,
}

impl QueryResultObserver for Inputs {
    fn on_check_valid_result(&mut self, result: &mut CheckValidResult) {
        if let CheckValidResult::Invalid { model_defs, .. } = result {
            self.bits = (0..self.arity)
                .map(|n| model_defs.get(&input(n)).map(|value| value.body.to_string()))
                .collect();
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn Any {
        self
    }
}

#[derive(PartialEq, Eq, Copy, Clone, Debug)]
enum Scalar {
    Bool,
    Signed(u32),
    Unsigned(u32),
}

impl Scalar {
    fn typ(self) -> Typ {
        match self {
            Self::Bool => bool_typ(),
            Self::Signed(n) | Self::Unsigned(n) => bv_typ(n),
        }
    }
}

/// A fixed array is a single shared arbitrary function from the target's
/// usize to its element bits. On valid indices this ranges over *every*
/// array of the declared length, without an enumeration or a size cutoff.
#[derive(PartialEq, Eq, Copy, Clone, Debug)]
enum Input {
    Scalar(Scalar),
    Array { element: Scalar, len: u64 },
}

struct Model {
    inputs: Vec<Input>,
    // A scalar has one component. Flat tuples have at least two.
    output: Vec<Scalar>,
    decls: Vec<Decl>,
    init: Vec<Stmt>,
    pre: Option<Expr>,
    body: Stmt,
}

fn result(field: usize) -> Ident {
    Arc::new(format!("check%output{field}"))
}

fn input(n: usize) -> Ident {
    Arc::new(format!("check%arg{n}"))
}

fn var(name: Ident, typ: Scalar) -> Decl {
    Arc::new(DeclX::Var(name, typ.typ()))
}

fn assign(name: Ident, value: Expr) -> Stmt {
    Arc::new(StmtX::Assign(name, value))
}

fn assertion(message: &str, value: Expr) -> Stmt {
    let error = AirMessageInterface {}.bare(MessageLevel::Error, message);
    Arc::new(StmtX::Assert(None, error, None, value))
}

fn block(stmts: Vec<Stmt>) -> Stmt {
    Arc::new(StmtX::Block(Arc::new(stmts)))
}

fn branch(cond: Expr, yes: Stmt, no: Stmt) -> Stmt {
    Arc::new(StmtX::Switch(Arc::new(vec![
        block(vec![Arc::new(StmtX::Assume(cond.clone())), yes]),
        block(vec![Arc::new(StmtX::Assume(mk_not(&cond))), no]),
    ])))
}
