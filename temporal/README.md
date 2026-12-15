# Temporal proofs and executable schedules

The [transfer example](demo/proof.rs) proves that weakly fair replies drain
any finite transfer. It uses the return contracts of the [Rust cursor](demo/transfer.rs).
The [explorer](demo/search.rs) drives those same methods with ordinary Rust.

Run from the repository root with Rust 1.100.1, Git, Bash, jq and the
[matching verifier, vstd and Z3](../FORK.md#build-and-run):

```sh
tools/check-temporal /path/to/verus
```

The gate accepts a clean verifier built from the checkout or from
[`de8ca4c3`](https://github.com/forever-and-ever/verus-1337/tree/de8ca4c3668950dff442bdaf203f70030135b74a).
It verifies the whole example and library under `--no-cheating`, compiles the
certificate checker, and runs the search separately. It then changes both
the method and its contract to consume zero entries. Local verification
still passes. The rank proof fails, the search finds a repeated reply,
and only the modified checker accepts that trace under weak fairness.

## Import

For ordinary Rust, add `verus-temporal` from this repository at a full Git
revision to a test or proof project. It depends only on `std`. Commit the
lockfile and run `cargo fetch --locked` before working offline.

For Verus, locate that same package's directory via `manifest_path` in
`cargo metadata --locked --offline --format-version 1`. Reference its
`mod.rs` from the proof root, **not** an opaque library export:

```rust
#![verus::untrusted]
#[path = "temporal/mod.rs"]
pub mod temporal;
pub use temporal::{action, defs, rules, state_machine};
```

The re-exports resolve upstream's crate-relative imports. Verify the root
with `verus --edition=2024 --crate-type=lib --no-cheating --output-json`.
Check both the exit status and the expected obligations in `func-details`.
The proof root and the Rust explorer share no runtime dependency.

## Prove progress

Use `defs::Execution<T>` with a state that records observable event labels.
Define the next-state relation through `call_requires` and `call_ensures`
of the actual transition. Determine whether an input is enabled from the
state **before** the step, independently of its effect.

`progress::descend(spec, next, input, pending, goal, rank)` proves
`spec.entails(lift_state(pending).leads_to(lift_state(goal)))` when:

- `spec` entails `always(lift_action(next))` and `weak_fairness(input)`.
- Wherever `pending && !goal`, the input is enabled.
- From there, each step either reaches the goal or preserves `pending`
  without increasing the natural-number rank. An input step that does
  not reach the goal must decrease the rank strictly.

Include the invariant in `pending`. Compose phases with `rules::leads_to_trans`.
A return contract alone does not show that any such execution exists.
`lasso::realize` extends a finite closed walk to an infinite execution;
`exhibit` in the example supplies fair completions after any finite delay.

## Search and replay

Implement [`verus_temporal::explore::Machine`](explore.rs) for one initial
input. Enumerate the desired input bounds outside `explore`. Repeated
`start` and `step` calls with the same events must reconstruct the same state;
encode nondeterminism in the event. Even `observe` may consume the state.

- `Observation` lists the key, request, goal, terminal status, enabled action
  instances and each offered event with the instances it fires. A deliberate
  stutter is an event. No choices means terminal or deadlock, never stutter.
- `explore(&machine, weak, limits)` searches for a request never followed by
  its goal. A goal at the request itself counts. Use distinct actions for
  distinct obligations, e.g. `Reply(worker)`, not one global reply.
- `Report::reach` returns a shortest retained prefix. `observations` exposes
  keys and enabled actions; `unexplored` lists the remaining choices.
  Check `frontier`, `fault`, `deadlock`, `unanswered` and `candidate`, or
  require `clear()` for no finding in the bounded projection.
- For a candidate, `replay` checks the prefix and one nonempty cycle from
  scratch. Each weakly fair action must fire on the cycle or be disabled at
  some point on it. Different clauses can require different edges, including
  edges on different simple cycles in one strongly connected component.

`explore` rejects inconsistent observations at a key. It cannot distinguish
identical observations with different futures. `explore_exact` and
`replay_exact` additionally compare concrete states using `Eq` at merges and
loop closure respectively. This still relies on the adapter, equality and
event enumeration. The state and edge caps bound the retained graph, not
the cost of calls or replay. The search is not a proof.

## Check a liveness witness

For `lasso::certify(init, next, request, goal, fair, states, entry, trigger_at)`,
prove `valid_lasso` over the actual predicates. Include the repeated endpoint
as the last state. `entry` is the prefix length; `trigger_at` names an
unanswered request at or before it. The theorem checks all edges, equality
of the endpoint and entry, and every weak-fairness clause. It constructs an
infinite execution violating `request ~> goal`. The relation must check the
labels; equality of search keys is insufficient. The goal stays false on
every suffix from `trigger_at`, not just on some later unanswered request.

For untrusted typed traces implement [`check::Monitor`](check.rs) and call
`check::validate`. Its acceptance proves the same violation. The monitor
chooses the predicates and fairness clauses, not the witness. See `Batch`
in the example for an edge check that calls the executable transition.

An execution allowed by a return contract need not be reproducible by Rust.
A finite Rust replay need not repeat forever. A projection needs a separate
lifting proof for that conclusion. Neither result proves call termination,
scheduler fairness, delivery by the environment or a deadline.

## Poll and cancellation

With a verifier built from this checkout, add `--poll` to
`tools/check-temporal /path/to/verus`. The base companion works with
`de8ca4c3`; the additional [forwarding check](../FORK.md#who-owns-a-guard-when-a-future-stops)
requires `--check-custody frame::write@1=forward:committed`.

The [writer](poll/frame.rs) owns an exclusive guard after writing a frame
prefix. Cancellation or unwind must seal the stream before granting another
writer access. The destructor publishes two bits: whether the stream is
sealed and whether the next writer may enter. The gate checks the child
poll and commit in both erasures, compares the release and scheduling
functions against rustc MIR, and proves the destructor's postcondition.

The [temporal proof](poll/proof.rs) separates two weak fairness assumptions:
the peer eventually supplies missing I/O and the executor eventually polls
a continuously runnable task. With notification, every waiting write
finishes, unwinds or is cancelled. Only a successful write lets the next
writer use the stream. There is no latency bound.

The [Rust driver](poll/drive.rs) polls, cancels and unwinds the generated
future with a real waker. It compares each observed event with the checked
transition. Without peer fairness, the task can sleep forever. Even under
both fairness assumptions, a dropped wake can leave a ready task
permanently unrunnable. Both schedules have independent lasso proofs.
The driver checks a finite projection, not a refinement proof for arbitrary
executors, streams or callees.

## Source

[`action.rs`](action.rs), [`defs.rs`](defs.rs), [`rules.rs`](rules.rs) and
[`state_machine.rs`](state_machine.rs) are unmodified
[verus-tla sources at ff97d67](https://github.com/anvil-verifier/verus-tla/tree/ff97d67bd2dd1e3f277dbf182d4c907aa7b0eee8/src)
under the [MIT license](LICENSE.verus-tla). The gate checks the Git blob IDs.
Their Cargo dependency graph is not used. The demo proves the executable
projection directly, without `exec_spec_unverified!` or generated helper
translations.
