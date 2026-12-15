//! Executable validation of typed traces. Nothing here depends on the explorer.
use super::lasso::{certify, fair_on_loop, unroll, valid_lasso, violates};
use crate::defs::*;
use vstd::prelude::*;

verus! {

/// Each test may reject conservatively. Acceptance must establish the
/// corresponding fact about the same relation used by the progress proof.
pub trait Monitor<T> {
    #[verifier::prophetic]
    spec fn init(&self) -> StatePred<T>;
    #[verifier::prophetic]
    spec fn next(&self) -> ActionPred<T>;
    #[verifier::prophetic]
    spec fn request(&self) -> StatePred<T>;
    #[verifier::prophetic]
    spec fn goal(&self) -> StatePred<T>;
    #[verifier::prophetic]
    spec fn fair(&self) -> Seq<ActionPred<T>>;

    fn initial(&self, s: &T) -> (ok: bool)
        ensures ok ==> (self.init())(*s);

    fn edge(&self, s: &T, t: &T) -> (ok: bool)
        ensures ok ==> (self.next())(*s, *t);

    fn requested(&self, s: &T) -> (ok: bool)
        ensures ok ==> (self.request())(*s);

    fn unanswered(&self, s: &T) -> (ok: bool)
        ensures ok ==> !(self.goal())(*s);

    fn same(&self, s: &T, t: &T) -> (ok: bool)
        ensures ok ==> *s == *t;

    fn clauses(&self) -> (n: usize)
        ensures n == self.fair().len();

    fn covers(&self, clause: usize, s: &T, t: &T) -> (ok: bool)
        requires clause < self.fair().len(),
        ensures ok ==> ({
            let a = self.fair()[clause as int];
            !enabled(a)(*s) || a(*s, *t)
        });
}

fn covered<T, M: Monitor<T>>(m: &M, states: &[T], entry: usize, clause: usize) -> (ok: bool)
    requires entry < states.len() - 1, clause < m.fair().len(),
    ensures ok ==> fair_on_loop(m.fair()[clause as int], states@, entry as nat),
{
    let mut i = entry;
    while i < states.len() - 1
        invariant
            entry <= i < states.len(),
            clause < m.fair().len(),
        decreases states.len() - i,
    {
        if m.covers(clause, &states[i], &states[i + 1]) {
            let ghost a = m.fair()[clause as int];
            assert(!enabled(a)(states@[i as int]) || a(states@[i as int], states@[i + 1]));
            return true;
        }
        i += 1;
    }
    false
}

/// The final element must repeat states[entry]. The monitor, not the
/// certificate, supplies the fairness clauses.
pub fn validate<T, M: Monitor<T>>(
    m: &M, states: &[T], entry: usize, trigger_at: usize,
) -> (ok: bool)
    ensures
        #![verifier::proof_note("An accepted finite certificate refutes the specified response")]
        ok ==> valid_lasso(m.init(), m.next(), m.request(), m.goal(), m.fair(),
            states@, entry as nat, trigger_at as nat),
        ok ==> violates(m.init(), m.next(), m.request(), m.goal(), m.fair(),
            unroll(states@, entry as nat)),
        ok ==> forall|i: nat| trigger_at <= i ==>
            !(m.goal())(#[trigger] unroll(states@, entry as nat).suffix(i).head()),
{
    if states.len() < 2 || trigger_at > entry || entry >= states.len() - 1 {
        return false;
    }
    if !m.initial(&states[0]) || !m.requested(&states[trigger_at])
        || !m.same(&states[entry], &states[states.len() - 1]) {
        return false;
    }
    let mut i = 0;
    while i < states.len() - 1
        invariant
            i < states.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] (m.next())(states@[k], states@[k + 1]),
            forall|k: int| trigger_at <= k < i ==> !(m.goal())(#[trigger] states@[k]),
        decreases states.len() - i,
    {
        if !m.edge(&states[i], &states[i + 1]) || (i >= trigger_at && !m.unanswered(&states[i])) {
            return false;
        }
        i += 1;
    }
    let count = m.clauses();
    let mut j = 0;
    while j < count
        invariant
            j <= count == m.fair().len(),
            entry < states.len() - 1,
            forall|k: int| 0 <= k < j ==> fair_on_loop(#[trigger] m.fair()[k], states@, entry as nat),
        decreases count - j,
    {
        if !covered(m, states, entry, j) {
            return false;
        }
        j += 1;
    }
    proof {
        certify(m.init(), m.next(), m.request(), m.goal(), m.fair(), states@,
            entry as nat, trigger_at as nat);
    }
    true
}

}
