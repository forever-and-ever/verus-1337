//! A finite certificate for an infinite violation of request ~> goal.
//! Each state includes the observable label of the step that entered it.
use crate::defs::*;
use vstd::prelude::*;

verus! {

/// Weak fairness needs a disabled state or a firing edge *on the loop*.
/// Witnesses can differ between action instances.
pub open spec fn fair_on_loop<T>(a: ActionPred<T>, states: Seq<T>, entry: nat) -> bool {
    exists|i: int| entry <= i < states.len() - 1
        && (!enabled(a)(#[trigger] states[i]) || a(states[i], states[i + 1]))
}

/// The duplicate endpoint checks the closing edge against the same
/// relation as the prefix. Equality here is equality of T, not of search keys.
pub open spec fn closed_walk<T>(
    init: StatePred<T>, next: ActionPred<T>, fair: Seq<ActionPred<T>>,
    states: Seq<T>, entry: nat,
) -> bool {
    &&& entry < states.len() - 1
    &&& states.last() == states[entry as int]
    &&& init(states[0])
    &&& forall|i: int| 0 <= i < states.len() - 1 ==> #[trigger] next(states[i], states[i + 1])
    &&& forall|j: int| 0 <= j < fair.len() ==> fair_on_loop(#[trigger] fair[j], states, entry)
}

/// The obligation can predate the loop, even if the request was a single pulse.
pub open spec fn valid_lasso<T>(
    init: StatePred<T>,
    next: ActionPred<T>,
    request: StatePred<T>,
    goal: StatePred<T>,
    fair: Seq<ActionPred<T>>,
    states: Seq<T>,
    entry: nat,
    trigger_at: nat,
) -> bool {
    &&& closed_walk(init, next, fair, states, entry)
    &&& trigger_at <= entry
    &&& request(states[trigger_at as int])
    &&& forall|i: int| trigger_at <= i < states.len() - 1 ==> !goal(#[trigger] states[i])
}

pub open spec fn conforms<T>(
    init: StatePred<T>, next: ActionPred<T>, fair: Seq<ActionPred<T>>, ex: Execution<T>,
) -> bool {
    &&& init(ex.head())
    &&& always(lift_action(next)).satisfied_by(ex)
    &&& forall|j: int| 0 <= j < fair.len() ==> weak_fairness(#[trigger] fair[j]).satisfied_by(ex)
}

pub open spec fn violates<T>(
    init: StatePred<T>, next: ActionPred<T>, request: StatePred<T>, goal: StatePred<T>,
    fair: Seq<ActionPred<T>>, ex: Execution<T>,
) -> bool {
    &&& conforms(init, next, fair, ex)
    &&& !lift_state(request).leads_to(lift_state(goal)).satisfied_by(ex)
}

// Fold time onto the prefix and the half-open interval [entry, end).
spec fn slot(time: nat, entry: nat, end: nat) -> nat
    decreases time,
{
    if time < end || end <= entry { time }
    else { slot((time - end + entry) as nat, entry, end) }
}

pub closed spec fn unroll<T>(states: Seq<T>, entry: nat) -> Execution<T> {
    Execution {
        nat_to_state: |i: nat| states[slot(i, entry, (states.len() - 1) as nat) as int],
    }
}

proof fn successor(time: nat, entry: nat, end: nat)
    requires entry < end,
    ensures
        slot(time, entry, end) < end,
        time >= entry ==> slot(time, entry, end) >= entry,
        slot(time + 1, entry, end) == if slot(time, entry, end) + 1 == end {
            entry
        } else {
            slot(time, entry, end) + 1
        },
    decreases time,
{
    if time >= end {
        successor((time - end + entry) as nat, entry, end);
    } else if time + 1 == end {
        assert(slot(entry, entry, end) == entry);
    }
}

// Every loop edge recurs after any finite prefix, including its closing edge.
proof fn recur(time: nat, entry: nat, end: nat, i: nat)
    requires entry <= i < end,
    ensures exists|d: nat| #[trigger] slot(time + d, entry, end) == i,
    decreases time,
{
    if time <= i {
        assert(slot(time + ((i - time) as nat), entry, end) == i);
    } else if time < end {
        let d = (end - time + i - entry) as nat;
        assert(slot(i, entry, end) == i);
        assert(slot(time + d, entry, end) == i);
    } else {
        let earlier = (time - end + entry) as nat;
        recur(earlier, entry, end, i);
        let d = choose|d: nat| #[trigger] slot(earlier + d, entry, end) == i;
        assert(slot(time + d, entry, end) == i);
    }
}

proof fn edge<T>(states: Seq<T>, entry: nat, time: nat)
    requires entry < states.len() - 1, states.last() == states[entry as int],
    ensures ({
        let i = slot(time, entry, (states.len() - 1) as nat) as int;
        let ex = unroll(states, entry).suffix(time);
        &&& 0 <= i < states.len() - 1
        &&& ex.head() == states[i]
        &&& ex.head_next() == states[i + 1]
    }),
{
    successor(time, entry, (states.len() - 1) as nat);
}

proof fn fair_run<T>(a: ActionPred<T>, states: Seq<T>, entry: nat)
    requires
        entry < states.len() - 1, states.last() == states[entry as int],
        fair_on_loop(a, states, entry),
    ensures weak_fairness(a).satisfied_by(unroll(states, entry)),
{
    let end = (states.len() - 1) as nat;
    let ex = unroll(states, entry);
    let i = choose|i: int| entry <= i < states.len() - 1
        && (!enabled(a)(#[trigger] states[i]) || a(states[i], states[i + 1]));
    let ready = lift_state(enabled(a));
    let fired = lift_action(a);
    assert forall|time: nat| #[trigger] always(ready).satisfied_by(ex.suffix(time)) implies
        eventually(fired).satisfied_by(ex.suffix(time)) by {
        recur(time, entry, end, i as nat);
        let d = choose|d: nat| #[trigger] slot(time + d, entry, end) == i;
        edge(states, entry, time + d);
        let here = ex.suffix(time).suffix(d);
        assert(ready.satisfied_by(here));
        assert(fired.satisfied_by(here));
    }
}

/// A non-vacuity witness for a temporal specification, with the given prefix.
pub proof fn realize<T>(
    init: StatePred<T>, next: ActionPred<T>, fair: Seq<ActionPred<T>>,
    states: Seq<T>, loop_start: nat,
)
    requires closed_walk(init, next, fair, states, loop_start),
    ensures
        conforms(init, next, fair, unroll(states, loop_start)),
        forall|i: nat| i < states.len() ==>
            #[trigger] unroll(states, loop_start).suffix(i).head() == states[i as int],
{
    let ex = unroll(states, loop_start);
    let end = (states.len() - 1) as nat;
    assert(slot(0, loop_start, end) == 0);
    assert forall|i: nat| #[trigger] lift_action(next).satisfied_by(ex.suffix(i)) by {
        edge(states, loop_start, i);
        let k = slot(i, loop_start, end) as int;
        assert(next(states[k], states[k + 1]));
    }
    assert forall|j: int| 0 <= j < fair.len() implies
        weak_fairness(#[trigger] fair[j]).satisfied_by(ex) by {
        fair_run(fair[j], states, loop_start);
    }
    assert forall|i: nat| i < states.len() implies
        #[trigger] ex.suffix(i).head() == states[i as int] by {
        if i == end {
            assert(slot(loop_start, loop_start, end) == loop_start);
            assert(slot(i, loop_start, end) == loop_start);
        } else {
            assert(slot(i, loop_start, end) == i);
        }
    }
}

/// Proves a permitted execution. This makes no determinism, reachability
/// or termination assumption about an implementation of the relation.
pub proof fn certify<T>(
    init: StatePred<T>,
    next: ActionPred<T>,
    request: StatePred<T>,
    goal: StatePred<T>,
    fair: Seq<ActionPred<T>>,
    states: Seq<T>,
    loop_start: nat,
    trigger_at: nat,
)
    requires valid_lasso(init, next, request, goal, fair, states, loop_start, trigger_at),
    ensures
        #![verifier::proof_note("A closed finite trace witnesses infinite weakly fair starvation")]
        violates(init, next, request, goal, fair, unroll(states, loop_start)),
        request(unroll(states, loop_start).suffix(trigger_at).head()),
        forall|i: nat| trigger_at <= i ==>
            !goal(#[trigger] unroll(states, loop_start).suffix(i).head()),
        exists|ex: Execution<T>| #[trigger] violates(init, next, request, goal, fair, ex),
{
    realize(init, next, fair, states, loop_start);
    let ex = unroll(states, loop_start);
    let end = (states.len() - 1) as nat;
    let stuck = ex.suffix(trigger_at);
    assert(slot(trigger_at, loop_start, end) == trigger_at);
    assert(lift_state(request).satisfied_by(stuck));
    assert forall|i: nat| trigger_at <= i implies !goal(#[trigger] ex.suffix(i).head()) by {
        successor(i, loop_start, end);
        let k = slot(i, loop_start, end);
        assert(trigger_at <= k < end);
        assert(!goal(states[k as int]));
    }
    assert forall|i: nat| !#[trigger] lift_state(goal).satisfied_by(stuck.suffix(i)) by {
        assert(!goal(ex.suffix(trigger_at + i).head()));
    }
    assert(!lift_state(request).implies(eventually(lift_state(goal))).satisfied_by(stuck));
    assert(violates(init, next, request, goal, fair, ex));
}

}
