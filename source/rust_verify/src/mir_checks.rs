//! Opt-in checks on the executable produced by rustc's second (erased) pass.
//! These checks can veto a build. Nothing they infer is assumed by a Verus proof.

mod custody;
mod translation;

pub(crate) use translation::Subjects;

use crate::verifier::Verifier;

use rustc_hir::def::DefKind;
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::DefId;

#[derive(clap::Args, Clone, Debug, Default)]
pub struct Checks {
    /// Check one Drop argument on every exit, including cancellation. Repeat for more arguments.
    #[arg(long, value_name = "PATH@ARG[=held|released]")]
    check_custody: Vec<custody::Request>,

    /// Prove that the checked scalar function and its erased rustc MIR agree. Repeatable.
    #[arg(long, value_name = "PATH")]
    pub(crate) check_translation: Vec<String>,
}

impl Checks {
    pub fn count(&self) -> usize {
        self.check_custody.len() + self.check_translation.len()
    }

    pub fn requested(&self) -> bool {
        self.count() != 0
    }
}

pub(crate) struct Session<'a> {
    args: &'a crate::config::ArgsX,
    subjects: &'a Subjects,
}

impl<'a> Session<'a> {
    pub fn for_verifier(verifier: &'a Verifier) -> Option<Self> {
        verifier
            .args
            .mir_checks
            .requested()
            .then_some(Self { args: &verifier.args, subjects: &verifier.translations })
    }

    pub fn run(self, tcx: TyCtxt<'_>) {
        for path in &self.args.mir_checks.check_translation {
            let id = resolve(tcx, path);
            if let Err(reason) = self.subjects.check(self.args, tcx, id, path) {
                tcx.dcx().span_fatal(tcx.def_span(id), format!("translation of {path}: {reason}"));
            }
        }
        for request in &self.args.mir_checks.check_custody {
            let id = resolve(tcx, &request.path);
            if let Err(reason) = custody::check(tcx, id, request) {
                tcx.dcx().span_fatal(
                    tcx.def_span(id),
                    format!("custody of {} argument {}: {reason}", request.path, request.arg),
                );
            }
        }
    }
}

fn resolve(tcx: TyCtxt<'_>, path: &str) -> DefId {
    let mut matches = tcx.hir_body_owners().map(|id| id.to_def_id()).filter(|&id| {
        matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn) && tcx.def_path_str(id) == path
    });
    match (matches.next(), matches.next()) {
        (Some(id), None) => id,
        _ => tcx.dcx().fatal(format!("expected one executable function at `{path}`")),
    }
}
