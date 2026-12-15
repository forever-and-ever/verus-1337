# verus-1337

This fork adds two checks on the Rust program that remains after proof
erasure. Both can reject a build. Neither supplies assumptions to Verus.
The [library extensions](#library-extensions) are separate: they include
proved algorithms and **trusted** specifications for external code.

The optional [temporal companion](temporal) proves progress from Rust
contracts and checks counterexamples independently of its schedule search.
Run `../tools/check-temporal "$VERUS_ROOT/verus" --poll` from `source/`
after the build below. The gate also requires Git, Bash and jq.

Based on [verus-lang/verus at c2ee7483](https://github.com/verus-lang/verus/commit/c2ee7483d80a0141c54b29955b53c1b4f8774bf6).
Tested on Linux x86-64 with Rust 1.100.1 and Z3 4.16.0.

## Build and run

From a fresh checkout with rustup and Python 3.10+:

```sh
cd source
rustup toolchain install
rustup component add rust-src
./tools/get-z3.sh
export VERUS_Z3_PATH="$PWD/z3"
cargo build --locked --release
target=$(cargo metadata --locked --no-deps --format-version 1 |
    python3 -c 'import json,sys; print(json.load(sys.stdin)["target_directory"])')
export VERUS_ROOT="$target/release"
export PATH="$VERUS_ROOT:$PATH"
cargo verus build --release --manifest-path vstd/Cargo.toml
../tools/check-fork "$VERUS_ROOT/verus"
```

Use this checkout’s `verus`, `cargo-verus` and `vstd` together. The last
command verifies, compiles and runs the [examples](examples/checked),
requires specific bad variants to fail, then runs the same sources under
ordinary Cargo. The AVX2 example reports a skip on hardware without AVX2.

On a clean Git build, `cargo verus new --lib sample` pins `vstd` to the
full commit in this fork. For an unpublished commit, set `vstd` to a path
dependency on the matching `source/vstd` directory instead. A version
ending in `.dirty` already uses the in-tree path.

The following commands also run from `source/`:

```sh
verus --no-cheating --check-plain --check-translation transfer \
    ../examples/checked/translation.rs

verus --no-cheating --check-plain \
    --check-custody double@1=held --check-custody nested@+Permit \
    --check-custody publish@1=rollback ../examples/checked/custody.rs
```

Use the local path rustc prints, e.g. `module::function`. Repeat flags
to check several targets. In a Cargo project with Verus enabled, use
`cargo verus build --fwd-verus-args-to roots -- --check-plain --check-translation module::function`
to avoid sending the same selector to dependencies. Check the exit status:
a failed MIR check can follow a successful proof. With `--output-json`,
`verification-results.mir-checks` counts successful target/pass pairs.
It is absent on failure; the ordinary proof error count alone is insufficient.

## Which program did Verus prove?

`--check-translation PATH` captures the statement tree (SST) that feeds
Verus’s verification conditions. It lowers the target’s optimized rustc
MIR independently. The check asks whether **any** input satisfying the
encoded preconditions can:

- reach a failing MIR assertion, an invalid index or an unreachable terminator;
- change a return component between the two programs;
- leave different contents in a caller’s mutable scalar, array or slice.

The two sides start with the same arbitrary arguments. Each buffer starts as
a function from indices to elements. A read sees the last executed write
to its index. One arbitrary observation index per writable buffer suffices:
if two final buffers differ, some such index distinguishes them. The example
`reorder` shows why write order matters even with a single mutable borrow.

The check rejects an empty encoded input domain. It imports no library axioms,
proof assertions or postconditions. For expensive word arithmetic it first
tries to prove agreement for **every** shared interpretation of multiplication,
division and remainder at the selected width. Only a proof can win that way.
Otherwise it retries with the actual operators. An unsupported term or an
inconclusive exact query is a failure, not a pass.

**Scope.** Monomorphic, nonrecursive, loop-free functions over booleans and
machine integers. Inputs can also be fixed arrays or direct references to
scalars, arrays and slices. Results can be scalar, a flat tuple of at least
two scalars, or unit with a mutable input. Supported operations include
branches, early returns, assignments, casts, shifts and integer arithmetic.
The checker recognizes slice length and lossless primitive integer `From`
in the proof body. General calls, indirect aliases and loops are outside the
fragment. The actual MIR matters: rustc may inline a conversion with
`-C opt-level=3` that remains an unsupported call otherwise.

**Erasure.** Verus normally compiles with ghost bodies erased but some
declarations retained. `--check-plain` also runs the checks on a fresh
expansion of the root crate without Verus’s three cfg selectors. It
keeps the same externs and Cargo feature graph. Plain-only files and
environment dependencies participate in Cargo invalidation. Checked
`.vir` exports are staged until the passes succeed.

To see a counterexample, run these separately. Both should fail:

```sh
verus --no-cheating --cfg negative --check-translation drift \
    ../examples/checked/translation.rs
verus --no-cheating --cfg negative --check-plain --check-translation plain_drift \
    ../examples/checked/translation.rs
```

The first differs at byte `0xad`. The second changes only under ordinary
Rust expansion. Without `--check-plain` the second check succeeds.

[Implementation](source/rust_verify/src/mir_checks/translation.rs) ·
[SST](source/rust_verify/src/mir_checks/translation/proof.rs) ·
[MIR](source/rust_verify/src/mir_checks/translation/executable.rs)

## Who owns a guard when a future stops?

`--check-custody PATH@1` follows the first argument, an owned value with
an explicit `Drop` implementation. `PATH@+module::Guard` instead tracks
each direct construction or successful call returning that type in the
selected MIR. This does not search inside containers or callees. Moving
a value moves its obligation. Dropping a different value of the same type
cannot settle it.

The checker explores the control-flow graph together with the locations of
live obligations, known branch values and the coroutine state. For an
`async fn` it follows the constructor into rustc’s poll body. Before the
first poll and after every `Pending`, it considers both polling and running
the generated cancellation shim. It also follows unwinding cleanup.
Repeated abstract states need not be explored again. An analysis exceeding
65,536 states fails.

| Selector | Additional condition |
| --- | --- |
| `PATH@1=held` | The guard is still owned at every suspension. For `+TYPE=held` at least one selected guard is live. |
| `PATH@1=released` | No selected guard is live at any suspension. |
| `PATH@1=rollback` | For an async `&mut` integer, Boolean or character, the pointee has its entry value at every suspension, cancellation exit and unwind. Only `Ready` may commit. |
| `PATH@1=forward:FIELD` | The async wrapper forwards a child poll and sets the guard's Boolean field to true only on completion. |

With or without a suffix, guard checks require destruction on return,
cancellation and unwind. They count entry to destruction, not successful
completion of its effects. Rollback tracks copies of the original scalar, not arbitrary algebraic
inverses. The checker rejects unsupported transfers and escapes, including
sending a guard to `forget`. It does not prove progress, repoll after `Ready`,
cover process abort or require callers to drop rather than leak a future.

**Forwarding.** Pass a guard with the named field initially false. Each
returning poll must reach the same direct `Future::poll` site exactly once.
Child `Pending` must yield outer `Pending` with the guard held. Child `Ready`
must precede the single true write and normal guard destruction before
outer `Ready`. Cancellation and unwinding cleanup must enter guard
destruction without that write. The checker rejects other guard accesses,
unmapped calls and reachable internal control-flow cycles, even bounded loops.
Repoll and cancellation after `Pending` are external choices, not such cycles.

The check relates poll **variants**, not payloads or the identity of the
child at the call site. It does not inspect the bodies of `IntoFuture`,
pin construction, child polls or destructors. Those calls can diverge.
The [partial-write example](temporal/README.md#poll-and-cancellation)
separately verifies the destructor and distinguishes a lost wake from
an absent I/O event.

[Analysis](source/rust_verify/src/mir_checks/custody.rs) ·
[Generated MIR fault injection](source/rust_verify/src/mir_checks/custody/tests.rs) ·
[Native cancellation and unwind](examples/checked/custody.rs)

## Library extensions

- [Iterators](source/vstd/std_specs/iter/adapters.rs):
  `copied`, `cloned`, `chain` and `filter_map` compose with upstream’s
  iterator laws. A partial consumer can trace an observed output to a
  callback result. A complete traversal with a deterministic callback contract
  gives sequence equality. A stateful `FnMut` need not return equal results
  on equal inputs. `lemma_fold_simulation` lifts a local transition law to
  a whole fold. [Examples](examples/checked/iterators.rs).
- [Borrows](examples/checked/borrows.rs): contracts for `mem::take` and
  `replace`, conditional moves and lazy initialization of options and hash
  entries, and mutable slice splits. A false `take_if` predicate can still
  mutate its argument. [`get_two_mut`](source/vstd/slice.rs) proves a frame
  for two disjoint updates in caller order.
- [Borrowed keys](source/vstd/hash_map.rs): `broadcast use group_key_view;`
  proves that inserting a `String` and querying or removing it by `&str` use
  the same key. `key_view` projects only the keys of a standard `HashMap`;
  the values need no `View`. These lemmas use the existing map invariant,
  hasher and borrowing contracts. [Round trip](examples/checked/borrows.rs).
- [AVX2](source/vstd/avx2.rs): 16 x86-64 stdarch intrinsics with byte-lane
  contracts and a runtime feature check. The [examples](examples/checked/avx2.rs)
  prove vector pipelines and compare the executable lane definitions against
  the CPU, including every 8-bit immediate for align, permute and shift.
- [Sequence edits](source/vstd/seq_edit.rs): `group_splice` reduces lengths
  and reads. Explicit lemmas cover undo, composition, conservation of
  multiplicities and sorted replacements in a transitive order.
- [Partitioning](source/vstd/partition.rs): `partition(n, k, i)` returns
  worker `i`’s half-open interval without forming `n * i`. For indivisible
  units and identical workers, the resulting allocation minimizes peak load
  and the sum of any common discrete convex cost of individual loads.
  [Clients](examples/checked/automation.rs).

## What you still trust

The comparison checks selected observables of two **encodings**. It assumes
well-defined Rust, rustc’s typing, MIR and coroutine conventions, Verus’s
precondition and bit-vector semantics, the two adapters, their shared memory
model, AIR and the solver. It does not establish that the ordinary verification
conditions are valid translations of every SST statement, that the chosen
contract expresses the author’s intent, or that LLVM and the CPU implement
the MIR. The custody analysis is a separate, unverified abstract interpreter.

The new library trust surface includes 16 intrinsic and 15 standard-library
`assume_specification` declarations, the external iterator and vector type
models, two iterator bridge axioms, detection and byte reinterpretation.
`--no-cheating` on a client does not prove these contracts. The splice,
fold and partition lemmas are proofs, not additional axioms.

## Reproduce the checks

Compare pairs of Rust expressions at optimization levels 0 and 3. For
each of 39 identities, also change the answer on exactly one pair of bytes.
The oracle runs both programs with rustc over all 65,536 input pairs. Both
erasure checks must accept every identity and give the actual counterexample
for each mutant.

```sh
python3 ../tools/check-translation.py "$VERUS_ROOT/verus"
```

Check the library’s optimized partitioner and the four executable functions
used in the intrinsic contracts, then run the verifier and supporting suites:

```sh
cargo verus build --release --manifest-path vstd/Cargo.toml -- \
    --check-plain --check-translation partition::partition \
    --check-translation avx2::shuffle_byte --check-translation avx2::align_byte \
    --check-translation avx2::permute_byte --check-translation avx2::shift_byte
./tools/get-cvc5.sh
export VERUS_CVC5_PATH="$PWD/cvc5"
cargo test --release --locked -p rust_verify_test
cargo test --release --locked --lib --tests -p air -p vir -p rust_verify \
    -p cargo-verus -p cargo-verus-toolchains -p line_count
VERUS_EXTRA_ARGS="-V cvc5" cargo test --release --locked \
    -p rust_verify_test --test mut_refs_slices_arrays -- --test-threads=4
```

The commands target the verifier suites. A blanket `cargo test --workspace`
also tries to link private rustc crates as test libraries and compile illustrative
fragments as doctests. Those targets fail on the upstream baseline as well.
