# System & Verification Architecture (`docs/architecture.md`)

`pauli-doily-bridge` is organized as a **six-layer, five-engine verification bridge** connecting deductive finite-geometry proofs with executable classical quantum simulation and tamper-evident cryptographic provenance.

```text
+-------------------------------------------------------------------------+
| Layer 1: Zero-Mathlib Lean 4.35.0 Deductive Core (lean/)                |
|   PauliAlgebra | DoilyContextuality | EightQubitSplits | BridgeContracts|
|   31 audited decls strictly in [propext, Quot.sound]; 0 Classical.choice|
+------------------------------------+------------------------------------+
                                     |
                                     v
+-------------------------------------------------------------------------+
| Layer 2: Six Independent Proof Kernels (CI bubblewrap sandbox)          |
|   lean | leanchecker-paranoid | lean4lean | nanoda | con-leche | con-ron|
+------------------------------------+------------------------------------+
                                     |
                                     v
+-------------------------------------------------------------------------+
| Layer 3: Adversarial Controls & Mutation Testing                        |
|   4 NonVacuity + 7 Adversarial Lean thms | live sorry/axiom CI tamper   |
|   6/6 Python source mutants | Moonlab sign-flip & wire-swap controls    |
+------------------------------------+------------------------------------+
                                     |
                                     v
+-------------------------------------------------------------------------+
| Layer 4: Four Independent Executable Engines (FNV-1a 2d6e76ef4b00f0e0)  |
|   Safe Rust (0 deps, 3-OS) | ISO C11 (ASan/UBSan + 100k fuzz + libFuzz) |
|   Python/NumPy Dense 2^n x 2^n Projectors | reference/naive_oracle.py   |
+------------------------------------+------------------------------------+
                                     |
                                     v
+-------------------------------------------------------------------------+
| Layer 5: Live Pinned Moonlab WebAssembly 1.2.1 Replay                   |
|   Algorithm 5.2 Clifford Diagonalizer -> 3,960 circuits -> 31,680 probs |
|   Max |Moonlab - NumPy| = 1.11e-15 | Wrong-parity mass = 0.0 exact      |
+------------------------------------+------------------------------------+
                                     |
                                     v
+-------------------------------------------------------------------------+
| Layer 6: Publication, Interactive Observatory & Cryptographic Provenance|
|   14-page AMS-LaTeX PDF (0 warnings) | Zero-CDN GitHub Pages (site/)    |
|   SHA-256 | DigiCert RFC 3161 (.tsr) | Bitcoin OTS (.ots) | SLSA | SWHID|
+-------------------------------------------------------------------------+
```

## Module Responsibilities
1. **Challenge/Solution Isolation (`lean/Challenge.lean`, `lean/PalomarChallenge.lean`):** Freezes all 20 Palomar Comparator theorem types independently from proof scripts (`lean/Solution.lean`, `lean/PalomarSolution.lean`) so independent kernels can confirm zero signature tampering.
2. **Pure-Kernel Constructive Proofs (`lean/PauliDoilyBridge/`):** Zero Mathlib, zero `Classical.choice`, zero `bv_decide`/`native_decide`. The doily contextuality degree `d = 3` is proved by 4-uniform double counting over 10 embedded odd-parity Peres–Mermin grids (`4 * misses >= 10 -> misses >= 3`), and the exact optimum count `16 * 40 = 640` is factored via the free `GF(2)^4` gauge action.
3. **Cross-Language Differential Engines (`rust/`, `c/`, `src/`, `reference/`):** Four completely independent codebases compile the canonical two-qubit doily, all 35 balanced `4+4` eight-qubit cuts, and all 32 projected four-qubit linear doilies, asserting bit-identical canonical FNV-1a digest `2d6e76ef4b00f0e0`.
4. **Live WebAssembly & Physics Applications (`scripts/`, `third_party/moonlab/`, `site/`):** Replays every certified doily context through the pinned upstream `tsotchke/moonlab` WASM binary (`cd3b2347`), executes Heisenberg XXZ/`H_2` commuting measurement grouping, verifies QGT spin spectroscopy against native QGTL C code and published `Cu(NO3)2·2.5D2O` data, and publishes an interactive zero-CDN browser observatory.
