verus-1337: proof support and schedule exploration for upstream Verus

## gate
- `tools/check` verifies the companion on stock Verus and exercises the Rust explorer and certificate controls

## invariants
- Under formalization: `semantics.md` alone defines correctness within its scope; presume conflicting code or proofs wrong
- Keep application proofs free of extra trusted declarations; build against unmodified upstream Verus and vstd
- When changing major companion features, update the terse bullet list at the top of `README.md`
