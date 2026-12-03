# Contributing

Contributions that strengthen formal proofs, add independent checkers, improve browser
accessibility, or extend the eight-qubit solid census to additional solids are welcome.

Before submitting changes:
1. Keep all Lean 4 proof modules strictly zero-Mathlib, zero-`Classical.choice`, zero-`sorry`,
   and zero-`native_decide` / `bv_decide`.
2. Ensure all five verification engines agree on the canonical FNV-1a digest and pass all
   negative mutation controls.
3. Keep `site/` strictly zero-CDN and free of private correspondence or local filesystem paths.
