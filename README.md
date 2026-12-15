# verus-1337

A companion library for [upstream Verus](https://github.com/verus-lang/verus) and stock vstd.

- [Map proofs](support/key_view.rs) for owned keys and borrowed string operations without a view of the values.
- [Temporal algebra](temporal) for progress from production contracts and checked infinite counterexamples.
- [Schedule exploration](temporal/explore.rs) and replay in ordinary Rust, using only `std`.

[Domain laws and limits](semantics.md) · [Transfer](temporal/demo/proof.rs) · [Cancellation and lost wakes](temporal/poll/proof.rs)

## Verify

Use the clean release build of the [pinned upstream revision](verus-rev),
its unmodified vstd, Rust 1.100.1 and Z3 4.16.0. With that distribution on
PATH, run `tools/check`. It needs Git, Bash, jq and the Rust toolchain.
The gate checks complete proof roots with `--no-cheating`, challenges
the progress and release laws and runs the ordinary Rust schedules.
It does not compare the proofs with optimized MIR.

To build a private distribution on Linux x86-64 with rustup, curl and unzip:

```sh
tools/build-stock "$HOME/.local/opt/verus-$(cut -c1-8 verus-rev)"
```

The destination must not exist. The build fetches the pinned upstream
sources and checks the solver archive. Put its `verus` on PATH or pass
the binary to `tools/check`. On managed hosts use the installed launcher.

## Use as source

Pin this repository separately from the compiler. Include
[`support/key_view.rs`](support/key_view.rs) as a proof-only module in
the untrusted root. Import `key_view::key_view` and use
`broadcast use key_view::group_key_view;` where the lemmas are needed.
The [round trip](support/proof.rs) uses an arbitrary value type.

For the temporal modules and the isolated Rust package
`verus-temporal`, see the [import instructions](temporal/README.md#import).
No proof-only dependency is required by the application binary.
