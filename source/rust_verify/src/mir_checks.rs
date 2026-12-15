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
    /// Check guard destruction or rollback of a borrowed scalar. Repeatable.
    ///
    /// ARG selects an owned Drop argument (numbered from 1), +TYPE selects direct
    /// guard acquisitions. Optionally require held or released on every Pending.
    /// With ARG=rollback, check that an async &mut scalar retains its original
    /// value at Pending, cancellation and unwind. Only Ready may commit.
    /// ARG=forward:FIELD requires a single forwarded child poll and a true
    /// guard field write on Ready only. The caller supplies an uncommitted guard.
    #[arg(
        long,
        value_name = "PATH@{ARG|+TYPE}[=held|released] | PATH@ARG={rollback|forward:FIELD}"
    )]
    check_custody: Vec<custody::Request>,

    /// Also check the root crate with Rust's ordinary macro erasure, before compiling.
    #[arg(long)]
    pub(crate) check_plain: bool,

    /// Compare results and writes on scalars, arrays and direct borrows, including slices. Repeatable.
    #[arg(long, value_name = "PATH")]
    pub(crate) check_translation: Vec<String>,
}

impl Checks {
    pub fn count(&self) -> usize {
        let targets = self.check_custody.len() + self.check_translation.len();
        if self.check_plain { 2 * targets } else { targets }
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

    /// Reject differences in cfg selection between a stub-preserving
    /// Verus build and an ordinary client of verus! or verus_verify.
    /// This checks the root crate with the same externs, not a rebuild of
    /// its dependencies under a different Cargo feature graph.
    pub fn preflight(
        &self,
        rustc_args: &[String],
        track_deps: bool,
    ) -> Result<Option<rustc_dep_info::Contents>, ()> {
        if !self.args.mir_checks.check_plain {
            return Ok(None);
        }
        // cfg can select a source file or environment variable seen by
        // neither Verus pass. Cargo must still invalidate the proof on change.
        let deps = track_deps
            .then(|| tempfile::NamedTempFile::new().map(|f| f.into_temp_path()))
            .transpose()
            .map_err(|e| eprintln!("error: cannot stage plain dep-info: {e}"))?;
        let mut callbacks = Plain { pending: Some(self), deps: deps.as_deref() };
        crate::driver::run_driver(rustc_args, &mut callbacks)?;
        if callbacks.pending.is_some() {
            eprintln!("error: rustc did not run the plain MIR checks");
            return Err(());
        }
        let Some(path) = deps else { return Ok(None) };
        let mut info = rustc_dep_info::Contents::read_file(&path)
            .map_err(|e| eprintln!("error: cannot read plain dep-info: {e}"))?;
        if info.targets.is_empty() {
            eprintln!("error: rustc did not record plain dep-info");
            return Err(());
        }
        info.targets.clear(); // only the real build produces artifacts
        Ok(Some(info))
    }

    pub fn run(&self, tcx: TyCtxt<'_>) {
        if cfg_set(tcx, "verus_keep_ghost_body") {
            tcx.dcx().fatal("MIR checks require ghost bodies to be erased");
        }
        let pass = if cfg_set(tcx, "verus_keep_ghost") { "Verus" } else { "plain Rust" };
        for path in &self.args.mir_checks.check_translation {
            let id = resolve(tcx, path);
            if let Err(reason) = self.subjects.check(self.args, tcx, id, path) {
                tcx.dcx().span_fatal(
                    tcx.def_span(id),
                    format!("{pass} translation of {path}: {reason}"),
                );
            }
        }
        for request in &self.args.mir_checks.check_custody {
            let id = resolve(tcx, &request.path);
            if let Err(reason) = custody::check(tcx, id, request) {
                tcx.dcx().span_fatal(
                    tcx.def_span(id),
                    format!("{pass} custody of {} {}: {reason}", request.path, request.source),
                );
            }
        }
    }
}

fn cfg_set(tcx: TyCtxt<'_>, name: &str) -> bool {
    tcx.sess.config.contains(&(rustc_span::Symbol::intern(name), None))
}

struct Plain<'a, 'v> {
    pending: Option<&'a Session<'v>>,
    deps: Option<&'a std::path::Path>,
}

impl rustc_driver::Callbacks for Plain<'_, '_> {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        use rustc_session::config::{OutFileName, OutputType, OutputTypes};
        // Cargo can supply these through workspace rustflags even before
        // Verus adds its own cfgs. Remove just the Verus erasure selectors.
        config.crate_cfg.retain(|cfg| {
            !matches!(cfg.trim(), "verus_only" | "verus_keep_ghost" | "verus_keep_ghost_body")
        });
        let mut outputs = vec![(OutputType::Metadata, None)];
        if let Some(path) = self.deps {
            outputs.push((OutputType::DepInfo, Some(OutFileName::Real(path.to_owned()))));
        }
        config.opts.output_types = OutputTypes::new(&outputs);
        config.opts.incremental = None;
        config.output_dir = None;
        config.output_file = None;
    }

    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        if cfg_set(tcx, "verus_only") || cfg_set(tcx, "verus_keep_ghost") {
            tcx.dcx().fatal("--check-plain cannot inherit Verus-specific cfg flags");
        }
        self.pending.take().expect("single plain analysis").run(tcx);
        rustc_driver::Compilation::Stop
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
