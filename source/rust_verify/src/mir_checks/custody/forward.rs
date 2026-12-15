//! A forwarding poll has one child observation. Its only commit is a
//! true write to the guard's selected field after Ready. Between a poll
//! entry and its return (or cancellation and its exit) the CFG must be
//! acyclic. Child calls and destructors are separate progress obligations.

use super::{Check, Code, Fact, Phase, Slot, State};
use petgraph::algo::toposort;
use petgraph::graphmap::DiGraphMap;
use rustc_middle::mir::{BasicBlock, Operand, Place, PlaceElem, RETURN_PLACE, Rvalue};
use rustc_middle::ty::{Ty, TyCtxt, TyKind};

#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub(super) enum Stage {
    #[default]
    Entry,
    Pending,
    Ready,
    Committed,
}

type Vertex = (Phase, BasicBlock);

#[derive(Default)]
pub(super) struct Forward {
    current: Option<Vertex>,
    internal: DiGraphMap<Vertex, ()>,
    site: Option<BasicBlock>,
    ready: bool,
}

pub(super) fn marker<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, name: &str) -> Check<usize> {
    let TyKind::Adt(adt, args) = ty.kind() else { return Err("expected a guard struct".into()) };
    if adt.is_struct() {
        for (index, field) in adt.non_enum_variant().fields.iter_enumerated() {
            if field.name.as_str() == name && field.ty(tcx, args).skip_normalization().is_bool() {
                return Ok(index.index());
            }
        }
    }
    Err(format!("expected a bool field named {name} on the guard"))
}

impl<'tcx> Code<'tcx> {
    // Outside a move or drop, this is the only allowed access to the guard.
    pub(super) fn commit(
        &self,
        state: &mut State,
        dest: Place<'tcx>,
        rhs: &Rvalue<'tcx>,
    ) -> Check<bool> {
        let Some(marker) = self.marker else { return Ok(false) };
        let [base @ .., PlaceElem::Field(index, _)] = dest.projection.as_slice() else {
            return Ok(false);
        };
        if index.index() != marker
            || !self.slots.project(dest.local, base).is_some_and(|s| state.guard(s))
        {
            return Ok(false);
        }
        if state.phase != Phase::Poll
            || state.stage != Stage::Ready
            || !matches!(rhs, Rvalue::Use(Operand::Constant(c), _) if c.const_.try_to_bool() == Some(true))
        {
            return Err("expected one true commit after child Ready".into());
        }
        state.stage = Stage::Committed;
        Ok(true)
    }

    pub(super) fn touches_guard(&self, state: &State, p: Place<'tcx>) -> bool {
        self.marker.is_some()
            && (0..=p.projection.len()).any(|n| {
                self.slots.project(p.local, &p.projection[..n]).is_some_and(|s| state.guard(s))
            })
    }
}

impl Forward {
    pub(super) fn enter(&mut self, phase: Phase, block: BasicBlock) {
        self.current = Some((phase, block));
    }

    pub(super) fn edge(&mut self, phase: Phase, block: BasicBlock) {
        if let Some(from) = self.current {
            self.internal.add_edge(from, (phase, block), ());
        }
    }

    pub(super) fn returned(&mut self, state: &mut State) -> Check {
        match (state.pending, state.stage) {
            (Some(false), Stage::Committed) => self.ready = true,
            (Some(true), Stage::Pending) => state.stage = Stage::Entry,
            _ => return Err("outer poll does not forward child Pending or committed Ready".into()),
        }
        // Repoll and cancellation are environment actions, not internal edges.
        self.current = None;
        Ok(())
    }

    pub(super) fn finish(&self) -> Check {
        if let Err(cycle) = toposort(&self.internal, None) {
            return Err(format!("possible internal stutter at {:?}", cycle.node_id()));
        }
        if !self.ready {
            return Err("no reachable committed Ready".into());
        }
        Ok(())
    }

    // Follow rustc's actual Poll discriminants, never a guessed numeric encoding.
    pub(super) fn call<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        code: &Code<'tcx>,
        block: BasicBlock,
        state: &State,
        func: &Operand<'tcx>,
        dest: Place<'tcx>,
    ) -> Check<Option<[State; 2]>> {
        let (id, _) = func.const_fn_def().ok_or("unmapped indirect call")?;
        let lang = tcx.lang_items();
        if state.phase != Phase::Poll
            || state.stage != Stage::Entry
            || code.body.basic_blocks[block].is_cleanup
        {
            return Err("unmapped call outside poll entry".into());
        }
        if Some(id) == lang.into_future_fn() || Some(id) == lang.new_unchecked_fn() {
            return Ok(None);
        }
        if Some(id) != lang.future_poll_fn() {
            return Err(format!("unmapped call to {}", tcx.def_path_str(id)));
        }
        if self.site.replace(block).is_some_and(|site| site != block) {
            return Err("more than one child poll site".into());
        }
        let local = dest.as_local().ok_or("expected a local child poll result")?;
        let slot = Slot::Local(local);
        if local == RETURN_PLACE || code.exposed.contains(&slot) {
            return Err("child poll result may escape".into());
        }
        let TyKind::Adt(adt, _) = code.body.local_decls[local].ty.kind() else {
            return Err("missing child Poll type".into());
        };
        let branch = |stage, tag| -> Check<State> {
            let (index, _) = adt
                .variants()
                .iter_enumerated()
                .find(|(_, v)| Some(v.def_id) == tag)
                .ok_or("unknown Poll variant")?;
            let mut successor = state.clone();
            successor.stage = stage;
            successor
                .known
                .insert(slot, Fact::Variant(adt.discriminant_for_variant(tcx, index).val));
            Ok(successor)
        };
        Ok(Some([
            branch(Stage::Ready, lang.poll_ready_variant())?,
            branch(Stage::Pending, lang.poll_pending_variant())?,
        ]))
    }
}
