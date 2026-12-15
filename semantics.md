# Verus companion semantics

This document defines the companion's domain and is authoritative for every
claim below. The examples interpret these laws; their environment assumptions
do not become guarantees about a client.

## Histories and obligations

An execution is an infinite sequence of states. A transition relates two
successive states. Include event identity in the state when two transitions
between otherwise equal states discharge different obligations. A finite
deadlock has no successor unless the model explicitly allows stuttering.

For an initial predicate I and relation N, each execution starts in I and
every step satisfies N. For a request predicate P and a goal Q, P leads to Q
when at every position satisfying P some position at or after it satisfies Q.
Choose P and Q for the same request. A response to a different request is
irrelevant even if an identifier was reused.

An input is enabled at a state if some legal successor takes that input.
Weak fairness for an input excludes suffixes on which it remains continuously
enabled but never occurs. It does not imply a deadline or the desired effect.
Prove progress from the allowed steps and declared premises. If P holds
without Q, the input is enabled, and every step either reaches Q or preserves
P without increasing a natural rank, then a strict decrease on each input
step suffices: an infinite failure would force infinitely many decreases.

## Counterexamples

A certificate gives a nonempty path from an initial state, a loop closing
exactly on an earlier state, and a request at or before the loop entry.
Every edge must satisfy N. The goal must be absent from that request onward.
Each weakly fair action fires on the loop or is disabled somewhere on it.
Repeating the loop then produces a fair infinite violation. The checker,
not the supplied trace, chooses the predicates and fairness clauses.

Search operates on a finite projection supplied by the application. The
application owns the initial choice, input alphabet, projection, equality
and deterministic replay of each event. A search result is a candidate until
checked against the intended relation. Key equality need not be state
equality. Truncation, dead ends and unexplored choices are not evidence of
success. Even a closed finite search addresses only its stated domain.

## Key projection

For a finite map m whose key equality agrees with equality of their views,
the projected domain contains exactly the views of its keys. Each projected
key denotes the original value, without requiring a view of that value.
Injectivity on the domain preserves cardinality. Insertion replaces exactly
one binding and returns its old value, if any. For owned strings, lookup,
membership and removal by a borrowed string use the same sequence of
characters. These laws require the map invariant and the corresponding
equality, borrowing and hashing contracts of the standard library.

## Evidence boundary

[Map proofs](support/key_view.rs) and [temporal proofs](temporal/mod.rs)
are checked as source against upstream Verus and its standard library.
The [transfer](temporal/demo/proof.rs) and [writer](temporal/poll/proof.rs)
exhibit progress and violations for their own relations. The [writer driver](temporal/poll/drive.rs)
exercises the actual future on finite schedules. A return contract does not
establish termination, and the abstract relation need not be an exact model
of an executor. No check here proves general compiler equivalence, fairness
of a scheduler, or completion of external effects.
