//! Follow one Drop argument or every direct acquisition of a selected guard type.
//! Obligations belong to individual values, never to a count of drops of their type.
//! An unknown consumer could forget it; only an actual drop discharges the obligation.
//! Explore the product of rustc's CFG and this finite state to a fixed point. A poll
//! returning Pending has two successors: poll again, or enter the *generated* drop shim.
//! The same choice exists before the very first poll.

#[cfg(test)]
mod tests;

use rustc_middle::mir::visit::{NonMutatingUseContext as Read, PlaceContext, Visitor};
use rustc_middle::mir::{
    AggregateKind, BasicBlock, Body, CoroutineLayout, Local, Location, Operand, Place, PlaceElem,
    RETURN_PLACE, Rvalue, START_BLOCK, StatementKind, TerminatorKind, UnwindAction,
};
use rustc_middle::ty::{CoroutineArgs, CoroutineArgsExt, TyCtxt, TyKind};
use rustc_span::def_id::DefId;
use rustc_span::sym;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::str::FromStr;

#[derive(Clone, Copy, Debug)]
enum Suspension {
    Either,
    Held,
    Released,
}

#[derive(Clone, Debug)]
pub(super) enum Source {
    Argument(usize),
    Acquired(String),
}

impl std::fmt::Display for Source {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Argument(n) => write!(f, "argument {n}"),
            Self::Acquired(name) => write!(f, "acquired {name}"),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Request {
    pub path: String,
    pub source: Source,
    suspension: Suspension,
}

impl FromStr for Request {
    type Err = &'static str;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        const USAGE: &str = "expected path@argument (numbered from 1) or path@+Type";
        let (path, rest) = s.split_once('@').ok_or(USAGE)?;
        let (index, suspension) = match rest.split_once('=') {
            None => (rest, Suspension::Either),
            Some((n, "held")) => (n, Suspension::Held),
            Some((n, "released")) => (n, Suspension::Released),
            Some(_) => return Err("expected held or released"),
        };
        if path.is_empty() {
            return Err(USAGE);
        }
        let source = match index.strip_prefix('+') {
            Some("") => return Err(USAGE),
            Some(name) => Source::Acquired(name.into()),
            None => Source::Argument(index.parse().ok().filter(|&n| n > 0).ok_or(USAGE)?),
        };
        Ok(Self { path: path.into(), source, suspension })
    }
}

type Check<T = ()> = Result<T, String>;

// A saved local can appear under different projections in poll and drop.
// Canonicalize with rustc's layout, never by field number or byte offset.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Slot {
    Local(Local),
    Capture(usize),
    Saved(usize),
}

#[derive(Clone, Copy)]
struct Frame<'tcx> {
    receiver: Local,
    layout: &'tcx CoroutineLayout<'tcx>,
}

#[derive(Clone, Copy)]
struct Slots<'tcx>(Option<Frame<'tcx>>);

impl Slots<'_> {
    fn frame(self, place: Place<'_>) -> bool {
        self.0.is_some_and(|frame| frame.receiver == place.local)
            && matches!(place.projection.as_slice(), [PlaceElem::Deref])
    }

    fn get(self, place: Place<'_>) -> Option<Slot> {
        if let Some(local) = place.as_local() {
            return Some(Slot::Local(local));
        }
        let frame = self.0?;
        if frame.receiver != place.local {
            return None;
        }
        match place.projection.as_slice() {
            [PlaceElem::Deref, PlaceElem::Field(i, _)] => Some(Slot::Capture(i.index())),
            [PlaceElem::Deref, PlaceElem::Downcast(_, variant), PlaceElem::Field(i, _)] => {
                Some(Slot::Saved(frame.layout.variant_fields.get(*variant)?.get(*i)?.index()))
            }
            _ => None,
        }
    }
}

struct Access<F>(F);

impl<'tcx, F: FnMut(Place<'tcx>, PlaceContext)> Visitor<'tcx> for Access<F> {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
        (self.0)(*place, context);
    }
}

struct Code<'tcx> {
    body: &'tcx Body<'tcx>,
    slots: Slots<'tcx>,
    exposed: HashSet<Slot>,
    acquisitions: HashMap<Location, Slot>,
}

impl<'tcx> Code<'tcx> {
    fn new(body: &'tcx Body<'tcx>, frame: Option<Frame<'tcx>>) -> Self {
        let slots = Slots(frame);
        let mut exposed = HashSet::new();
        // Never follow a drop flag or dispatch temporary through a possible alias.
        Access(|place, context: PlaceContext| {
            if (context.is_borrow() || context.is_address_of())
                && let Some(slot) = slots.get(place)
            {
                exposed.insert(slot);
            }
        })
        .visit_body(body);
        Self { body, slots, exposed, acquisitions: HashMap::new() }
    }

    // Match the declared type, including its module path. Count only direct
    // constructors and successful calls returning that type, not moves or the
    // fields of some larger return value. Classify once, outside the fixpoint.
    fn watch(&mut self, tcx: TyCtxt<'tcx>, name: &str) -> Check {
        let mut record = |at, dest: Place<'tcx>| -> Check {
            let TyKind::Adt(adt, _) = dest.ty(&self.body.local_decls, tcx).ty.kind() else {
                return Ok(());
            };
            if tcx.def_path_str(adt.did()) == name {
                if tcx.adt_destructor(adt.did()).is_none() {
                    return Err(format!("{name} has no Drop implementation"));
                }
                let slot = self.slots.get(dest).ok_or("acquisition into unsupported projection")?;
                self.acquisitions.insert(at, slot);
            }
            Ok(())
        };
        for (block, data) in self.body.basic_blocks.iter_enumerated() {
            for (statement_index, statement) in data.statements.iter().enumerate() {
                if let StatementKind::Assign(assign) = &statement.kind
                    && let (dest, Rvalue::Aggregate(..)) = &**assign
                {
                    record(Location { block, statement_index }, *dest)?;
                }
            }
            if let TerminatorKind::Call { destination, target: Some(_), .. } =
                &data.terminator().kind
            {
                record(Location { block, statement_index: data.statements.len() }, *destination)?;
            }
        }
        Ok(())
    }

    fn scalar(&self, state: &State, operand: &Operand<'tcx>) -> Option<u128> {
        match operand {
            Operand::Constant(c) if c.const_.ty().is_bool() => {
                c.const_.try_to_bool().map(u128::from)
            }
            _ => state.known.get(&self.slots.get(operand.place()?)?).copied(),
        }
    }

    fn owns(&self, state: &State, place: Place<'tcx>) -> bool {
        self.slots.get(place).is_some_and(|slot| state.owners.contains(&slot))
    }

    // Only simple moves and recognized destruction (handled before this check)
    // may consume or replace the value. In particular, reject &mut, an aggregate
    // that hides the owner, a closure capture, and arbitrary calls by value.
    fn ordinary_use(&self, state: &State, at: Location) -> Check {
        if state.owners.is_empty() {
            return Ok(());
        }
        let mut result = Ok(());
        let mut visitor = Access(|place, context| {
            if self.owns(state, place)
                && !matches!(
                    context,
                    PlaceContext::NonUse(_)
                        | PlaceContext::NonMutatingUse(
                            Read::Inspect
                                | Read::SharedBorrow
                                | Read::FakeBorrow
                                | Read::PlaceMention
                        )
                )
            {
                result = Err(format!("untracked transfer or mutation of {place:?} ({context:?})"));
            }
        });
        let block = &self.body.basic_blocks[at.block];
        if let Some(statement) = block.statements.get(at.statement_index) {
            visitor.visit_statement(statement, at);
        } else {
            visitor.visit_terminator(block.terminator(), at);
        }
        result
    }

    fn statements(&self, tcx: TyCtxt<'tcx>, block: BasicBlock, state: &mut State) -> Check {
        for (statement_index, statement) in
            self.body.basic_blocks[block].statements.iter().enumerate()
        {
            let at = Location { block, statement_index };
            match &statement.kind {
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    let slot = Slot::Local(*local);
                    if state.owners.contains(&slot) {
                        return Err("owner storage reused before destruction".into());
                    }
                    state.known.remove(&slot);
                }
                StatementKind::Assign(assign) => {
                    let (dest, value) = &**assign;
                    if let Rvalue::Use(Operand::Move(source), _) = value
                        && let Some(from) = self.slots.get(*source)
                        && state.owners.remove(&from)
                    {
                        state.claim(
                            self.slots.get(*dest).ok_or("move to unsupported projection")?,
                        )?;
                        continue;
                    }
                    self.ordinary_use(state, at)?;
                    if let Some(&slot) = self.acquisitions.get(&at) {
                        state.claim(slot)?;
                    }
                    if let Some(slot) = self.slots.get(*dest) {
                        let known = match value {
                            Rvalue::Use(op, _) => self.scalar(state, op),
                            Rvalue::Discriminant(p) if self.slots.frame(*p) => {
                                Some(state.variant as u128)
                            }
                            _ => None,
                        };
                        state.known.remove(&slot);
                        if let Some(n) = known
                            && !self.exposed.contains(&slot)
                        {
                            state.known.insert(slot, n);
                        }
                        if state.phase == Phase::Poll && slot == Slot::Local(RETURN_PLACE) {
                            state.pending = match value {
                                Rvalue::Aggregate(kind, _) => match &**kind {
                                    AggregateKind::Adt(did, variant, ..) => {
                                        let id = tcx.adt_def(*did).variant(*variant).def_id;
                                        if Some(id) == tcx.lang_items().poll_pending_variant() {
                                            Some(true)
                                        } else if Some(id) == tcx.lang_items().poll_ready_variant()
                                        {
                                            Some(false)
                                        } else {
                                            None
                                        }
                                    }
                                    _ => None,
                                },
                                _ => None,
                            };
                        }
                    }
                }
                StatementKind::SetDiscriminant { place, variant_index }
                    if self.slots.frame(**place) =>
                {
                    state.variant = variant_index.index();
                }
                StatementKind::SetDiscriminant { place, .. }
                    if state.phase == Phase::Poll && place.as_local() == Some(RETURN_PLACE) =>
                {
                    state.pending = None;
                }
                StatementKind::Intrinsic(..) => return Err("unsupported MIR intrinsic".into()),
                _ => self.ordinary_use(state, at)?,
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Phase {
    Run,
    Poll,
    Cancel,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct State {
    phase: Phase,
    variant: usize,
    owners: BTreeSet<Slot>,
    known: BTreeMap<Slot, u128>,
    pending: Option<bool>,
}

impl State {
    fn claim(&mut self, slot: Slot) -> Check {
        if slot == Slot::Local(RETURN_PLACE) {
            return Err("returned the owner instead of dropping it".into());
        }
        if !self.owners.insert(slot) {
            return Err(format!("overwrote live owner at {slot:?}"));
        }
        Ok(())
    }
}

struct Machine<'tcx> {
    tcx: TyCtxt<'tcx>,
    code: Code<'tcx>,
    cancel: Option<Code<'tcx>>,
    suspension: Suspension,
    todo: VecDeque<(BasicBlock, State)>,
    seen: HashSet<(BasicBlock, State)>,
    suspended: bool,
    discharged: bool,
    completed: bool,
}

impl<'tcx> Machine<'tcx> {
    fn new(
        tcx: TyCtxt<'tcx>,
        code: Code<'tcx>,
        cancel: Option<Code<'tcx>>,
        suspension: Suspension,
    ) -> Self {
        Self {
            tcx,
            code,
            cancel,
            suspension,
            todo: VecDeque::new(),
            seen: HashSet::new(),
            suspended: false,
            discharged: false,
            completed: false,
        }
    }

    fn run(mut self, owner: Option<Slot>) -> Check {
        let asynchronous = self.cancel.is_some();
        let initial = State {
            phase: if asynchronous { Phase::Poll } else { Phase::Run },
            variant: CoroutineArgs::UNRESUMED,
            owners: owner.into_iter().collect(),
            known: BTreeMap::new(),
            pending: None,
        };
        self.enqueue(START_BLOCK, initial.clone());
        if asynchronous {
            self.enqueue(START_BLOCK, State { phase: Phase::Cancel, ..initial });
        }
        while let Some((block, state)) = self.todo.pop_front() {
            if self.seen.len() > 65_536 {
                return Err("custody state budget exceeded".into());
            }
            let phase = state.phase;
            let variant = state.variant;
            self.step(block, state)
                .map_err(|why| format!("{phase:?} state {variant} {block:?}: {why}"))?;
        }
        if !self.discharged {
            return Err("no reachable destruction".into());
        }
        if !self.completed {
            return Err("no reachable exit".into());
        }
        if !matches!(self.suspension, Suspension::Either) && !self.suspended {
            return Err("no reachable suspension to check".into());
        }
        Ok(())
    }

    fn enqueue(&mut self, block: BasicBlock, state: State) {
        if self.seen.insert((block, state.clone())) {
            self.todo.push_back((block, state));
        }
    }

    fn exit(&mut self, state: &State, why: &str) -> Check {
        if let Some(owner) = state.owners.first() {
            return Err(format!("still owns {owner:?} at {why}"));
        }
        self.completed = true;
        Ok(())
    }

    fn unwind(&mut self, action: UnwindAction, state: State) -> Check {
        match action {
            UnwindAction::Cleanup(bb) => self.enqueue(bb, state),
            UnwindAction::Continue => return self.exit(&state, "unwind"),
            UnwindAction::Unreachable | UnwindAction::Terminate(_) => {}
        }
        Ok(())
    }

    fn poll_return(&mut self, mut state: State) -> Check {
        match state.pending.take() {
            Some(false) if state.variant == CoroutineArgs::RETURNED => {
                return self.exit(&state, "Ready");
            }
            Some(true) if state.variant >= CoroutineArgs::RESERVED_VARIANTS => {}
            _ => return Err("unknown poll result or invalid coroutine state".into()),
        }
        self.suspended = true;
        let layout = self.code.slots.0.ok_or("missing frame")?.layout;
        let saved = layout.variant_fields.iter().nth(state.variant).ok_or("invalid suspension")?;
        let persists = |slot: Slot| match slot {
            Slot::Capture(_) => true,
            Slot::Local(_) => false,
            Slot::Saved(id) => saved.iter().any(|i| i.index() == id),
        };
        if state.owners.iter().any(|&slot| !persists(slot)) {
            return Err("owner not stored in the suspended frame".into());
        }
        match self.suspension {
            Suspension::Held if state.owners.is_empty() => {
                return Err("dropped before suspension".into());
            }
            Suspension::Released if !state.owners.is_empty() => {
                return Err("still held at suspension".into());
            }
            _ => {}
        }
        // No poll-stack local, including a drop flag, survives across a suspension.
        state.known.retain(|&slot, _| persists(slot));
        self.enqueue(START_BLOCK, state.clone());
        self.enqueue(START_BLOCK, State { phase: Phase::Cancel, ..state });
        Ok(())
    }

    fn step(&mut self, block: BasicBlock, mut state: State) -> Check {
        let code = match state.phase {
            Phase::Run | Phase::Poll => &self.code,
            Phase::Cancel => self.cancel.as_ref().ok_or("missing cancellation MIR")?,
        };
        code.statements(self.tcx, block, &mut state)?;
        let data = &code.body.basic_blocks[block];
        let at = Location { block, statement_index: data.statements.len() };
        let term = &data.terminator().kind;
        let dropped = match term {
            TerminatorKind::Drop { place, .. } => Some(*place),
            TerminatorKind::Call { func, args, .. }
                if func
                    .const_fn_def()
                    .is_some_and(|(id, _)| self.tcx.is_diagnostic_item(sym::mem_drop, id))
                    && args.len() == 1 =>
            {
                args[0].node.place()
            }
            _ => None,
        };
        if let Some(slot) = dropped.and_then(|p| code.slots.get(p))
            && state.owners.remove(&slot)
        {
            // Count entry to the destructor even if the destructor itself panics.
            self.discharged = true;
        } else {
            code.ordinary_use(&state, at)?;
        }
        match term {
            TerminatorKind::Goto { target } => self.enqueue(*target, state),
            TerminatorKind::SwitchInt { discr, targets } => {
                if let Some(n) = code.scalar(&state, discr) {
                    self.enqueue(targets.target_for_value(n), state);
                } else {
                    for &target in targets.all_targets() {
                        self.enqueue(target, state.clone());
                    }
                }
            }
            TerminatorKind::Call { destination, target, unwind, .. } => {
                if let Some(slot) = code.slots.get(*destination) {
                    state.known.remove(&slot);
                }
                if let Some(bb) = target {
                    // An unwinding constructor has not returned a guard.
                    let mut success = state.clone();
                    if destination.as_local() == Some(RETURN_PLACE) {
                        success.pending = None;
                    }
                    if let Some(&slot) = code.acquisitions.get(&at) {
                        success.claim(slot)?;
                    }
                    self.enqueue(*bb, success);
                }
                return self.unwind(*unwind, state);
            }
            TerminatorKind::Drop { target, unwind, drop: None, .. }
            | TerminatorKind::Assert { target, unwind, .. } => {
                self.enqueue(*target, state.clone());
                return self.unwind(*unwind, state);
            }
            TerminatorKind::Return if state.phase == Phase::Poll => return self.poll_return(state),
            TerminatorKind::Return => return self.exit(&state, "return"),
            TerminatorKind::UnwindResume => return self.exit(&state, "unwind"),
            TerminatorKind::UnwindTerminate(_) | TerminatorKind::Unreachable => {}
            _ => return Err("unsupported MIR terminator".into()),
        }
        Ok(())
    }
}

fn coroutine<'tcx>(
    tcx: TyCtxt<'tcx>,
    factory: &Body<'tcx>,
    arg: Option<Local>,
) -> Check<(Code<'tcx>, Code<'tcx>, Option<Slot>)> {
    // Cross the factory / poll ABI only when rustc moves the selected argument
    // straight into the returned frame. Do not infer capture order from source.
    let entry = &factory.basic_blocks[START_BLOCK];
    let mut captures = entry.statements.iter().filter_map(|stmt| {
        let StatementKind::Assign(assign) = &stmt.kind else { return None };
        let (dest, Rvalue::Aggregate(kind, fields)) = &**assign else { return None };
        let AggregateKind::Coroutine(id, _) = &**kind else { return None };
        if dest.as_local() != Some(RETURN_PLACE) {
            return None;
        }
        let owner = if let Some(arg) = arg {
            let i = fields
                .iter()
                .position(|op| matches!(op, Operand::Move(p) if p.as_local() == Some(arg)))?;
            Some(Slot::Capture(i))
        } else {
            None
        };
        Some((*id, owner))
    });
    let Some((id, owner)) = captures.next() else {
        return Err("argument not captured by the async body".into());
    };
    if captures.next().is_some()
        || !matches!(entry.terminator().kind, TerminatorKind::Return)
        || !tcx.coroutine_is_async(id)
    {
        return Err("unsupported future constructor".into());
    }
    let poll = tcx.optimized_mir(id);
    let layout = poll.coroutine_layout_raw().ok_or("missing coroutine layout")?;
    let drop = poll.coroutine_drop().ok_or("missing synchronous cancellation shim")?;
    let first = Local::from_usize(1);
    let receiver = poll.basic_blocks[START_BLOCK].statements.iter().find_map(|stmt| {
        let StatementKind::Assign(assign) = &stmt.kind else { return None };
        let (dest, Rvalue::Use(op, _)) = &**assign else { return None };
        let source = op.place()?;
        if source.local == first && matches!(source.projection.as_slice(), [PlaceElem::Field(i, _)] if i.index() == 0) {
            dest.as_local()
        } else {
            None
        }
    }).ok_or("unsupported poll receiver")?;
    let mut code = Code::new(poll, Some(Frame { receiver, layout }));
    let mut cancel = Code::new(drop, Some(Frame { receiver: first, layout }));
    // A reference into the frame can outlive one invocation of poll.
    code.exposed.extend(cancel.exposed.iter().copied());
    cancel.exposed.extend(code.exposed.iter().copied());
    Ok((code, cancel, owner))
}

pub(super) fn check<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, request: &Request) -> Check {
    let body = tcx.optimized_mir(id);
    let arg = match request.source {
        Source::Argument(n) => {
            if n > body.arg_count {
                return Err("argument out of range".into());
            }
            let arg = Local::from_usize(n);
            let TyKind::Adt(adt, _) = body.local_decls[arg].ty.kind() else {
                return Err("expected an owned argument with a Drop implementation".into());
            };
            if tcx.adt_destructor(adt.did()).is_none() {
                return Err("argument has no Drop implementation".into());
            }
            Some(arg)
        }
        Source::Acquired(_) => None,
    };
    let (mut code, mut cancel, owner) = if tcx.asyncness(id).is_async() {
        let (code, drop, owner) = coroutine(tcx, body, arg)?;
        (code, Some(drop), owner)
    } else {
        (Code::new(body, None), None, arg.map(Slot::Local))
    };
    if let Source::Acquired(name) = &request.source {
        code.watch(tcx, name)?;
        if let Some(drop) = &mut cancel {
            drop.watch(tcx, name)?;
        }
    }
    Machine::new(tcx, code, cancel, request.suspension).run(owner)
}
