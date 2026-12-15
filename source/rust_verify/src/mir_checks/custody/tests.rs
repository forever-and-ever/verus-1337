//! Ordinary safe Rust examples cannot tell whether the checker actually read the
//! drop shim: rustc generates correct cleanup. Break one edge of the real machine.

use super::*;
use rustc_driver::Compilation;
use rustc_interface::interface::{Compiler, Config};
use rustc_session::config::Input;

struct MutationTest(bool);

impl rustc_driver::Callbacks for MutationTest {
    fn config(&mut self, config: &mut Config) {
        config.input = Input::Str {
            name: rustc_span::FileName::Custom("custody.rs".into()),
            input: r#"
                pub struct Ticket(pub u8);
                impl Drop for Ticket { fn drop(&mut self) {} }
                pub struct Writer { pub committed: bool }
                impl Drop for Writer { fn drop(&mut self) {} }
                pub async fn write<F: std::future::Future<Output = ()>>(mut w: Writer, io: F) {
                    io.await;
                    w.committed = true;
                }
                pub async fn run(t: Ticket) {
                    std::future::pending::<()>().await;
                    let _moved = t;
                    std::future::pending::<()>().await;
                }
            "#
            .into(),
        };
    }

    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let factory = tcx.optimized_mir(super::super::resolve(tcx, "run"));
        let check = |fault: Option<Phase>| {
            let (mut poll, mut drop, owner) = coroutine(tcx, factory, Some(Local::from_usize(1)))?;
            if let Some(phase) = fault {
                let code = if phase == Phase::Cancel { &mut drop } else { &mut poll };
                let body = tcx.arena.alloc(code.body.clone());
                for block in body.basic_blocks_mut() {
                    // Keep unpolled cleanup intact. For poll, change only the unwind path.
                    if phase == Phase::Poll && !block.is_cleanup {
                        continue;
                    }
                    let term = block.terminator_mut();
                    if let TerminatorKind::Drop { place, target, .. } = term.kind
                        && matches!(code.slots.get(place), Some(Slot::Saved(_)))
                    {
                        term.kind = TerminatorKind::Goto { target };
                    }
                }
                code.body = body;
            }
            Machine::new(tcx, poll, Some(drop), Suspension::Held).run(owner)
        };
        check(None).unwrap();
        let cancel = check(Some(Phase::Cancel)).unwrap_err();
        assert!(cancel.contains("Cancel state 3") && cancel.contains("still owns"), "{cancel}");
        let panic = check(Some(Phase::Poll)).unwrap_err();
        assert!(panic.contains("at unwind"), "{panic}");

        // A lost repoll still keeps custody of the guard and returns a
        // well-formed Pending. Only the mapping to the child poll is broken.
        let factory = tcx.optimized_mir(super::super::resolve(tcx, "write"));
        let (mut poll, mut drop, owner) =
            coroutine(tcx, factory, Some(Local::from_usize(1))).unwrap();
        let body = tcx.arena.alloc(poll.body.clone());
        let pending = body
            .basic_blocks
            .iter_enumerated()
            .find_map(|(bb, data)| {
                data.statements.iter().find_map(|stmt| match &stmt.kind {
                    StatementKind::SetDiscriminant { place, variant_index }
                        if poll.slots.frame(**place)
                            && variant_index.index() == CoroutineArgs::RESERVED_VARIANTS =>
                    {
                        Some(bb)
                    }
                    _ => None,
                })
            })
            .unwrap();
        let TerminatorKind::SwitchInt { targets, .. } =
            &mut body.basic_blocks_mut()[START_BLOCK].terminator_mut().kind
        else {
            panic!("missing poll dispatch");
        };
        let suspension = targets
            .iter()
            .position(|(value, _)| value == CoroutineArgs::RESERVED_VARIANTS as u128)
            .unwrap();
        targets.all_targets_mut()[suspension] = pending;
        poll.body = body;
        poll.marker = Some(0);
        drop.marker = Some(0);
        let mode = Suspension::Forward("committed".into());
        let lost = Machine::new(tcx, poll, Some(drop), mode).run(owner).unwrap_err();
        assert!(lost.contains("Poll state 3") && lost.contains("does not forward"), "{lost}");

        self.0 = true;
        Compilation::Stop
    }
}

#[test]
fn missing_cancellation_or_unwind_cleanup() {
    let mut test = MutationTest(false);
    let args = ["rustc", "--crate-type=lib", "--edition=2024", "custody.rs"].map(String::from);
    rustc_driver::run_compiler(&args, &mut test);
    assert!(test.0);
}
