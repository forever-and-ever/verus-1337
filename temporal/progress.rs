//! Progress under weak fairness of an input, not of its effect.
use crate::defs::*;
use crate::rules::{
    entails_implies_leads_to, leads_to_exists_intro, leads_to_rank_step_one, leads_to_trans,
    leads_to_weaken, or_leads_to, wf1,
};
use vstd::prelude::*;

verus! {

/// Stuttering and arbitrary decreases are allowed. The last step can
/// discharge the obligation without preserving the rank or invariant.
pub proof fn descend<T>(
    spec: TempPred<T>,
    next: ActionPred<T>,
    input: ActionPred<T>,
    pending: StatePred<T>,
    goal: StatePred<T>,
    rank: spec_fn(T) -> nat,
)
    requires
        spec.entails(always(lift_action(next))),
        spec.entails(weak_fairness(input)),
        forall|s: T| #[trigger] pending(s) && !goal(s) ==> enabled(input)(s),
        forall|s: T, t: T| pending(s) && !goal(s) && #[trigger] next(s, t)
            ==> goal(t) || (pending(t) && rank(t) <= rank(s)
                && (input(s, t) ==> rank(t) < rank(s))),
    ensures
        #![verifier::proof_note("Every pending request reaches its goal under weakly fair input")]
        spec.entails(lift_state(pending).leads_to(lift_state(goal))),
{
    // Level zero is the goal; level n + 1 admits every rank up to n.
    let level = |n: nat| lift_state(|s: T| goal(s) || (pending(s) && rank(s) < n));
    assert forall|n: nat| #![trigger level(n)] n > 0 implies
        spec.entails(level(n).leads_to(level((n - 1) as nat))) by {
        let p = |s: T| pending(s) && !goal(s) && rank(s) < n;
        let q = |s: T| goal(s) || (pending(s) && rank(s) < n - 1);
        wf1(spec, next, input, p, q);
        entails_implies_leads_to(spec, lift_state(goal), lift_state(q));
        or_leads_to(spec, lift_state(p), lift_state(goal), lift_state(q));
        leads_to_weaken(spec, lift_state(p).or(lift_state(goal)), lift_state(q),
            level(n), level((n - 1) as nat));
    }
    leads_to_rank_step_one(spec, level);
    leads_to_exists_intro(spec, level, level(0));
    assert forall|ex: Execution<T>| #[trigger] lift_state(pending).satisfied_by(ex)
        implies tla_exists(level).satisfied_by(ex) by {
        assert(level(rank(ex.head()) + 1).satisfied_by(ex));
    }
    entails_implies_leads_to(spec, lift_state(pending), tla_exists(level));
    leads_to_trans(spec, lift_state(pending), tla_exists(level), level(0));
    entails_implies_leads_to(spec, level(0), lift_state(goal));
    leads_to_trans(spec, lift_state(pending), level(0), lift_state(goal));
}

}
