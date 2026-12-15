#![cfg_attr(verus_keep_ghost, verus::untrusted)]
#[cfg(verus_keep_ghost)]
#[path = "../mod.rs"]
pub mod temporal;
#[cfg(verus_keep_ghost)]
pub use temporal::{action, defs, rules, state_machine};
pub mod frame;

#[cfg(verus_keep_ghost)]
use defs::*;
#[cfg(verus_keep_ghost)]
use frame::{Cut, Event, retire, schedule};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn initial() -> StatePred<Cut> {
    |s: Cut| s.lane == (false, false) && !s.ready && s.runnable && s.event == Event::Delay
}

pub open spec fn settled() -> StatePred<Cut> {
    |s: Cut| s.lane.0 || s.lane.1
}

pub open spec fn offered(s: Cut, event: Event) -> bool {
    match event {
        Event::Delay => true,
        Event::Cancel => !settled()(s),
        Event::Arrive => !settled()(s) && !s.ready,
        Event::Poll | Event::Unwind => !settled()(s) && s.runnable,
    }
}

pub open spec fn input(event: Event) -> ActionPred<Cut> {
    |s: Cut, t: Cut| offered(s, event) && t.event == event
}

#[verifier::prophetic]
pub open spec fn next(notify: bool) -> ActionPred<Cut> {
    |s: Cut, t: Cut| {
        let poll = t.event == Event::Poll;
        let fault = t.event == Event::Unwind;
        let cancel = t.event == Event::Cancel;
        let dispatch = (s.ready, s.runnable, t.event == Event::Arrive, poll || fault, cancel, notify);
        &&& offered(s, t.event)
        &&& call_requires(schedule, dispatch)
        &&& call_ensures(schedule, dispatch, (t.ready, t.runnable))
        &&& if fault || cancel || (poll && s.ready) {
            &&& call_requires(retire, (s.lane.0, poll))
            &&& call_ensures(retire, (s.lane.0, poll), t.lane)
        } else {
            t.lane == s.lane
        }
    }
}


#[verifier::prophetic]
spec fn policy(notify: bool) -> TempPred<Cut> {
    always(lift_action(next(notify))).and(weak_fairness(input(Event::Poll)))
        .and(weak_fairness(input(Event::Arrive)))
}

spec fn waiting() -> StatePred<Cut> {
    |s: Cut| !settled()(s) && !s.ready
}

spec fn awake() -> StatePred<Cut> {
    |s: Cut| !settled()(s) && s.ready && s.runnable
}

proof fn outcomes(notify: bool, s: Cut, t: Cut)
    requires next(notify)(s, t),
    ensures
        #![verifier::proof_note("Cancellation and unwind seal before unlocking; only Ready admits the next writer")]
        t.event == Event::Cancel || t.event == Event::Unwind ==> t.lane == (true, false),
        t.event == Event::Poll && s.ready ==> t.lane == (false, true),
        t.event == Event::Poll && !s.ready ==> t.lane == (false, false) && !t.runnable,
        settled()(s) ==> t.lane == s.lane,
{}

// Once the I/O is ready and the wake observed, only scheduling is needed.
proof fn repoll(spec: TempPred<Cut>, notify: bool)
    requires
        spec.entails(always(lift_action(next(notify)))),
        spec.entails(weak_fairness(input(Event::Poll))),
    ensures
        #![verifier::proof_note("A runnable operation with ready I/O resolves under fair dispatch")]
        spec.entails(lift_state(awake()).leads_to(lift_state(settled()))),
{
    let poll = input(Event::Poll);
    assert forall|s: Cut| #[trigger] awake()(s) implies enabled(poll)(s) by {
        assert(poll(s, Cut { event: Event::Poll, ..s }));
    }
    rules::wf1(spec, next(notify), poll, awake(), settled());
}

proof fn response()
    ensures
        #![verifier::proof_note("With delivered wakes, fair dispatch and fair I/O resolve every waiting write")]
        policy(true).entails(lift_state(waiting()).leads_to(lift_state(settled()))),
{
    let spec = policy(true);
    let arrive = input(Event::Arrive);
    let target = |s: Cut| settled()(s) || awake()(s);
    assert forall|s: Cut| #[trigger] waiting()(s) implies enabled(arrive)(s) by {
        assert(arrive(s, Cut { event: Event::Arrive, ..s }));
    }
    rules::wf1(spec, next(true), arrive, waiting(), target);
    repoll(spec, true);
    let goal = lift_state(settled());
    rules::entails_implies_leads_to(spec, goal, goal);
    rules::or_leads_to(spec, goal, lift_state(awake()), goal);
    rules::leads_to_weaken(spec, goal.or(lift_state(awake())), goal, lift_state(target), goal);
    rules::leads_to_trans(spec, lift_state(waiting()), lift_state(target), goal);
}

proof fn starvation()
    ensures
        #![verifier::proof_note("Scheduling cannot replace peer readiness or a lost wake")]
        exists|ex: Execution<Cut>| #[trigger] temporal::lasso::violates(
            initial(), next(true), waiting(), settled(), seq![input(Event::Poll)], ex),
        exists|ex: Execution<Cut>| #[trigger] temporal::lasso::violates(
            initial(), next(false), waiting(), settled(),
            seq![input(Event::Poll)].push(input(Event::Arrive)), ex),
{
    let s = Cut { lane: (false, false), ready: false, runnable: true, event: Event::Delay };
    let p = Cut { runnable: false, event: Event::Poll, ..s };
    let idle = Cut { event: Event::Delay, ..p };
    let arrived = Cut { ready: true, event: Event::Arrive, ..p };
    let lost = Cut { event: Event::Delay, ..arrived };
    let poll = input(Event::Poll);
    let io = input(Event::Arrive);
    let silence = seq![s, p, idle, idle];
    assert(!enabled(poll)(silence[2]));
    assert(temporal::lasso::fair_on_loop(poll, silence, 2));
    temporal::lasso::certify(initial(), next(true), waiting(), settled(), seq![poll], silence, 2, 0);
    let dropped = seq![s, p, arrived, lost, lost];
    assert(!enabled(poll)(dropped[3]));
    assert(!enabled(io)(dropped[3]));
    assert(temporal::lasso::fair_on_loop(poll, dropped, 3));
    assert(temporal::lasso::fair_on_loop(io, dropped, 3));
    temporal::lasso::certify(initial(), next(false), waiting(), settled(), seq![poll].push(io), dropped, 3, 0);
}

fn delayed(Ghost(delay): Ghost<nat>)
    ensures
        #![verifier::proof_note("A fair write may stay suspended for an arbitrary finite delay")]
        exists|ex: Execution<Cut>|
            #[trigger] policy(true).satisfied_by(ex) && initial()(ex.head())
            && (forall|i: nat| i <= delay + 1 ==> !settled()(#[trigger] ex.suffix(i).head()))
            && ex.suffix(delay + 3).head().lane == (false, true),
{
    let start = Cut::start();
    let p = start.apply(Event::Poll, true);
    let idle = p.apply(Event::Delay, true);
    let ready = idle.apply(Event::Arrive, true);
    let complete = ready.apply(Event::Poll, true);
    let tail = complete.apply(Event::Delay, true);
    proof {
        let states = Seq::new(delay + 6, |i: int| if i == 0 { start } else if i == 1 { p }
            else if i < delay + 2 { idle } else if i == delay + 2 { ready }
            else if i == delay + 3 { complete } else { tail });
        let entry = delay + 4;
        assert forall|i: int| 0 <= i < states.len() - 1 implies
            #[trigger] next(true)(states[i], states[i + 1]) by {
            assert(next(true)(idle, idle));
            assert(next(true)(tail, tail));
        }
        let poll = input(Event::Poll);
        let io = input(Event::Arrive);
        assert(!enabled(poll)(states[entry as int]));
        assert(!enabled(io)(states[entry as int]));
        assert(temporal::lasso::fair_on_loop(poll, states, entry));
        assert(temporal::lasso::fair_on_loop(io, states, entry));
        temporal::lasso::realize(initial(), next(true), seq![poll, io], states, entry);
        let ex = temporal::lasso::unroll(states, entry);
        assert(temporal::lasso::conforms(initial(), next(true), seq![poll, io], ex));
        assert(weak_fairness(poll).satisfied_by(ex));
        assert(weak_fairness(io).satisfied_by(ex));
        assert(policy(true).satisfied_by(ex));
        assert forall|i: nat| i <= delay + 1 implies !settled()(#[trigger] ex.suffix(i).head()) by {
            assert(ex.suffix(i).head() == states[i as int]);
        }
        assert(ex.suffix(delay + 3).head() == complete);
    }
}

}
