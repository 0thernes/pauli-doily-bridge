# Pauli–Doily–Moonlab Bridge (`pauli-doily-bridge`)

[![Live Observatory](https://img.shields.io/badge/Live_Observatory-GitHub_Pages-0f5c64)](https://0thernes.github.io/pauli-doily-bridge/)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0_(0_Mathlib)-1b6b3a)](./lean/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](./LICENSE)

Machine-checked **Lean 4.35.0** formalization (zero Mathlib, zero `Classical.choice`, zero `sorry`, zero external native checkers) and five-engine computational verification bridging **finite-geometry Pauli contextuality** (`W(3,2) ≅ GQ(2,2)` and all 35 balanced `4+4` factorizations of the eight-qubit totally isotropic real `PG(3,2)` solid on `Q⁺(15,2)`) with **live Tsotchke Moonlab WebAssembly simulation**, **Hamiltonian commuting measurement grouping**, and **quantum geometric tensor (QGT) spin spectroscopy**.

- **Interactive Zero-CDN Browser Observatory:** <https://0thernes.github.io/pauli-doily-bridge/>
  - [Lab 1: Two-Qubit Doily & Peres–Mermin Fixed-Answer Explorer](https://0thernes.github.io/pauli-doily-bridge/doily-bridge.html)
  - [Lab 2: All 35 Eight-Qubit Splits & Live In-Browser Moonlab WASM Replay](https://0thernes.github.io/pauli-doily-bridge/splits-and-replay.html)
  - [Lab 3: Tsotchke 30-Repo Bridge, Grouping Pilot & QGT Spectroscopy](https://0thernes.github.io/pauli-doily-bridge/tsotchke-bridge.html)
  - [Interactive Lean 4.35.0 Dependency Blueprint](https://0thernes.github.io/pauli-doily-bridge/blueprint/)
- **Compiled AMS-LaTeX White Paper (0 warnings, 8 pages):** [`dist/Donahue_2026_pauli_doily_bridge.pdf`](./dist/Donahue_2026_pauli_doily_bridge.pdf) · [Clean-room arXiv tarball](./dist/arxiv_submission.tar.gz)

> **Status & Honest Verification Boundary:** This repository and white paper are independent open-source research artifacts (**not externally peer reviewed**). All Moonlab WebAssembly and QGTL replays run on classical CPU hardware using pinned upstream artifacts; no physical quantum processor or quantum hardware advantage is claimed. See [`LIMITATIONS.md`](./LIMITATIONS.md) and [`CLAIMS.md`](./CLAIMS.md).

---

## Key Verified Results

1. **All 4 Formal Bridge Challenges Closed (`QCB-001`–`QCB-004`) in Pure-Kernel Lean 4.35.0:**
   - **`QCB-001` (`PauliAlgebra.lean`, `T1a`–`T1f`):** Exact $2\times 2$ Gaussian-integer matrix derivation of single-qubit and arbitrary-width $n$-qubit Pauli multiplication, commutation symmetry, real-phase parity, and triple-sign symmetry.
   - **`QCB-004` (`DoilyContextuality.lean`, `T2a`–`T2d`):** Pure-kernel proof of `d = 3` for the two-qubit doily `W(3,2) ≅ GQ(2,2)` via its 4-uniform cover by all 10 embedded odd-parity Peres–Mermin grids (`4 * misses ≥ 10 → misses ≥ 3`, replacing external `bv_check` / LRAT), plus exact optimal sheet count `16 × 40 = 640` out of `2^15 = 32,768`.
   - **`QCB-002` (`EightQubitSplits.lean`, `T3a`–`T3e`):** Complete classification of all **35 balanced `4+4` cuts** of the eight-qubit totally isotropic real `PG(3,2)` solid `⟨ZZZIXZIX, IXIXXIXZ, IXYIXYIZ, XZXZYIIY⟩ ⊂ Q⁺(15,2)`:
     - Pairing-matrix symmetry `Ω_L = Ω_R` across all 35 cuts,
     - Exact alternating-rank census **`{0: 1, 2: 18, 4: 16}`** (unique rank-0 cut `1278|3456` with 35 projected lines; 18 rank-2 cuts with 19 projected lines),
     - Exact 8-edge slot-pair parity law characterizing all 16 rank-4 cuts,
     - Full kernel certification of **all 32 projected four-qubit linear doilies** (`480` signed four-qubit contexts): every half is a genuine `GQ(2,2)` doily with exact **`d = 3`** and **`640` optimal sheets**, and exact negative-line distribution **`{3: 3, 5: 16, 7: 13}`** (revealing three minimal-negativity four-qubit doilies `4678`, `1358`, `1458` alongside `1236|4578` `(7,5)` and `1678|2345` `(5,7)`).
   - **`QCB-003` (`BridgeContracts.lean`, `T4a`–`T4d`):** Formal DIMACS 4-clause CNF parity equivalence, exact 8-outcome Born joint-probability wrong-parity-zero & normalization law, discrete spectral Cauchy–Schwarz bound `M_{-1}^2 ≤ M_0 · g` for the quantum geometric tensor, and formal proofs of audited Tsotchke CHSH Bell-test angle and standard-error bounds.

2. **Five-Engine Bit-Identical Cross-Verification (`2d6e76ef4b00f0e0`):**

| Engine | Scope Verified | Primary Assurance | Canonical Digest / Audit |
|---|---|---|---|
| **Lean 4.35.0** | `QCB-001`–`QCB-004` (31 audited decls) | Strictly `[propext, Quot.sound]`, 0 Mathlib | `leanchecker --fresh` & `leanchecker-paranoid --fresh` |
| **Safe Rust** (`rust/`) | 2Q doily + 35 cuts + 32×32,768 sheets + mutations | `#![forbid(unsafe_code)]`, `clippy -D warnings`, 0 deps | `2d6e76ef4b00f0e0` |
| **ISO C11** (`c/`) | 2Q doily + 35 cuts + 32 projected doilies + 100k fuzz | `-std=c11 -Werror -Wpedantic`, ASan/UBSan | `2d6e76ef4b00f0e0` |
| **Python + NumPy** (`src/`) | 33 doilies × 15 contexts × 8 states = 31,680 dense probs | Wrong-parity `0.0`; norm err `4.44e-16`; Hypothesis | `2d6e76ef4b00f0e0` |
| **Moonlab WASM 1.2.1** (`scripts/`) | 3,960 live Clifford circuits (31,888 gates; 31,680 probs) | Max diff vs NumPy `1.11e-15`; wrong-parity `0`; sign-flip L1 `2.0`; wire-swap caught on 346/480 4Q contexts | `2d6e76ef4b00f0e0` |

---

## Verbatim Lean 4.35.0 `#print axioms` Audit

Checked directly via `lake env lean VerifyAxioms.lean` (verified automatically by `scripts/check_readme_axioms.py` in CI). All 31 declarations depend strictly on a subset of `[propext, Quot.sound]` — **zero `Classical.choice`**, **zero `sorryAx`**, **zero `Lean.ofReduceBool` / `Lean.trustCompiler`**.

```text
'PauliDoilyBridge.Palomar.prove_t1a' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t1b' does not depend on any axioms
'PauliDoilyBridge.Palomar.prove_t1c' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t1d' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t1e' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t1f' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t2a' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t2b' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t2c' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t2d' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t3a' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t3b' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t3c' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t3d' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t3e' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t4a' does not depend on any axioms
'PauliDoilyBridge.Palomar.prove_t4b' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t4c' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t4d' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_all_bridge_theorems' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.NonVacuity.nv1_pauli_triple_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv2_doily_optimal_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv3_metod_two_splits_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv4_bridge_contracts_witness' does not depend on any axioms
'PauliDoilyBridge.AdversarialTests.adv1_doily_not_ge_4' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv2_pm_square_not_ge_2' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv3_wrong_sign_mutation_rejected' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv4_rank0_cut_not_doily' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv5_rank2_cut_not_doily' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv6_dimacs_rejects_wrong_parity' does not depend on any axioms
'PauliDoilyBridge.AdversarialTests.adv7_cauchy_schwarz_tight_single_gap' does not depend on any axioms
```

---

## Quick Replication

See [`REPLICATION.md`](./REPLICATION.md) for full instructions. Summary commands:

```bash
# 1. Lean 4.35.0 build, axiom audit, and independent fresh/paranoid kernel verification
cd lean && lake build && lake env lean VerifyAxioms.lean \
  && lake env leanchecker --fresh PalomarSolution \
  && lake env leanchecker-paranoid --fresh PalomarSolution && cd ..

# 2. Safe Rust verifier
cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- --json && cd ..

# 3. Strict ISO C11 verifier + ASan/UBSan + 100,000-iteration fuzz
cd c && make test && make sanitize && cd ..

# 4. Python exact dense-projector oracle + Hypothesis property suite + live Moonlab WASM replay
python scripts/generate_fixture_v2.py
node scripts/replay_moonlab_wasm.mjs
pytest -v tests/test_bridge.py
python scripts/check_readme_axioms.py
```

---

## Author, Attribution & License

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`).
- **License:** Apache License 2.0 ([`LICENSE`](./LICENSE)); see [`THIRD_PARTY_NOTICES.md`](./THIRD_PARTY_NOTICES.md) for MIT-licensed vendored `tsotchke/moonlab` WebAssembly artifacts (`cd3b2347`).
- **AI Assistance Disclosure:** This repository, its formal proofs, and manuscript were built with AI-assisted coding and proof-engineering workflows; all mathematical and numerical claims are independently machine-checked by the Lean 4.35.0 kernel and four executable engines.
