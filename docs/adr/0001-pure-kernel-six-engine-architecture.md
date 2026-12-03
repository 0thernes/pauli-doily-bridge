# ADR 0001: Zero-Mathlib Pure-Kernel Lean 4 Proofs, Six-Kernel Replay, and Five-Engine Canonical Digest Architecture

- **Status:** Accepted
- **Date:** 2026-12-03
- **Author:** Alexander Stephen Donahue

## Context
Formalizing multi-qubit Pauli contextuality (`W(3,2) ≅ GQ(2,2)` and the 35 balanced `4+4` cuts of an eight-qubit totally isotropic `PG(3,2)` solid) while simultaneously validating executable quantum-simulation software (`tsotchke/moonlab` WebAssembly and QGTL spectroscopy) presents two classic failure modes:
1. Heavy proof dependencies (Mathlib) or external decision tactics (`bv_decide`/`native_decide`) bloat the trusted code base and introduce `Classical.choice` or compiler-trusted primitives.
2. Formal proofs alone cannot detect sign, endianness, or numerical defects inside third-party WebAssembly or native C simulators.

## Decision
1. **Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Core:** Build all formalizations directly on Lean 4.35.0 core (`Init`), proving `d = 3` via pure-kernel 4-uniform double counting over the 10 embedded odd-parity Peres–Mermin grids (`4 * misses >= 10 -> misses >= 3`) and factoring the `32,768` valuations via the `GF(2)^4` symplectic gauge quotient (`16 * 40 = 640`).
2. **Six-Kernel Palomar Comparator Replay:** Separate immutable theorem signatures (`PalomarChallenge.lean`) from proofs (`PalomarSolution.lean`) and replay all 20 targets inside `bubblewrap` across all six independent Lean 4.35.0 checkers, backed by live `sorry` and custom-`axiom` tamper-rejection tests.
3. **Five-Engine Canonical FNV-1a Digest (`2d6e76ef4b00f0e0`):** Cross-check identical algebraic invariants across Safe Rust (`#![forbid(unsafe_code)]`), strict ISO C11 (ASan/UBSan + 100k fuzz + libFuzzer), Python/NumPy dense projectors, an unoptimized `reference/naive_oracle.py`, and live pinned Moonlab WebAssembly 1.2.1 (`3,960` Clifford-diagonalized circuits).
4. **Zero-CDN Browser Observatory & Tamper-Evident Provenance:** Serve `site/` with zero external network dependencies and strict CSP, and seal datasets with `MANIFEST.sha256`, `data/MANIFEST.sha256`, DigiCert RFC 3161 (`.tsr`), 3-calendar Bitcoin OpenTimestamps (`.ots`), and GitHub Actions SLSA attestations.

## Consequences
- **Positive:** Clean Lean builds complete in seconds; 31/31 declarations audit strictly within `[propext, Quot.sound]`; any 1-bit divergence across any engine immediately breaks digest parity; all 33 doilies execute live in pinned Moonlab WASM both in CI and in the user's browser.
- **Trade-off:** Maintaining five synchronized engines and a 6-kernel CI gate requires disciplined updates whenever new solid families are added in future releases (`ROADMAP.md`).
