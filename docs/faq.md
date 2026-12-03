# Frequently Asked Questions (`docs/faq.md`)

## 1. Does this repository use a real quantum computer or claim quantum advantage?
**No.** Every statevector replay (`tsotchke/moonlab` WebAssembly 1.2.1) and quantum geometric tensor calculation runs on classical CPU hardware. The project provides formally verified algebraic benchmarks and regression suites for classical quantum-simulation software.

## 2. Why build the Lean 4 proofs without Mathlib and without `Classical.choice`?
Removing Mathlib cuts clean-build time from tens of minutes to a few seconds, shrinks the trusted code base dramatically, eliminates non-constructive choice axioms (`Classical.choice`), and lets all six independent Lean 4.35.0 proof checkers (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) audit every single declaration strictly within `[propext, Quot.sound]`.

## 3. Why avoid `bv_decide` or `native_decide` for `d = 3`?
`native_decide` trusts the entire Lean compiler and runtime (`Lean.ofReduceBool` / `Lean.trustCompiler`), and `bv_decide` delegates to an external SAT solver + LRAT certificate checker. Instead, `DoilyContextuality.lean` proves `d = 3` purely inside the Lean kernel in four lines by double-counting over the 10 embedded odd-parity Peres–Mermin grids (`4 * misses >= 10 -> misses >= 3`).

## 4. What is the canonical FNV-1a digest `2d6e76ef4b00f0e0`?
It is the deterministic 64-bit FNV-1a hash (`Algorithm 5.3` in the white paper) computed independently by Rust, ISO C11, Python/NumPy, `reference/naive_oracle.py`, and Node.js/Moonlab over all 15 lines of the two-qubit doily `W(3,2)`, all 35 balanced `4+4` cut ranks of the eight-qubit solid, and all 480 signed lines across the 32 projected four-qubit linear doilies. Any single-bit discrepancy in any observable, sign, or cut rank breaks digest parity immediately.

## 5. Has the white paper undergone external peer review?
**No.** Version `1.1.0` is an independent open-source preprint developed with disclosed AI assistance; all mathematical theorems are mechanically verified by six independent Lean 4.35.0 kernels and five independent software engines.

## 6. How can I inspect the results without installing Lean, Rust, or C?
Open the live zero-CDN browser observatory at <https://0thernes.github.io/pauli-doily-bridge/> — it executes the real pinned Moonlab WebAssembly 1.2.1 binary directly inside your browser with zero external network calls.
