# Pauli–Doily–Moonlab Bridge (`pauli-doily-bridge`)

[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Live Observatory](https://img.shields.io/badge/Live_Observatory-GitHub_Pages-0f5c64)](https://0thernes.github.io/pauli-doily-bridge/)
[![Lean 4.35.0](https://img.shields.io/badge/Lean_4.35.0-6_Kernels_(0_Mathlib)-1b6b3a)](./lean/)
[![License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](./LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/Paper_%26_Docs-CC--BY--4.0-lightgrey.svg)](./LICENSE-DOCS)

Machine-checked **Lean 4.35.0** formalization (zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `bv_decide`/`native_decide`, replayed across **6 independent proof kernels**) and five-engine computational verification bridging **finite-geometry Pauli contextuality** (`W(3,2) ≅ GQ(2,2)`, all 35 balanced `4+4` factorizations of the eight-qubit totally isotropic real `PG(3,2)` solid on `Q⁺(15,2)`, and Metod Saniga's three four-qubit geometric plates: PPIG `Q⁺(7,2)`, Conwell heptad `W(5,2)` / Klein quadric `Q⁺(5,2)`, and the 9-PPIG octad of 8 troilies) with **live Tsotchke Moonlab WebAssembly 1.2.1 simulation**, **Hamiltonian commuting measurement grouping**, and **quantum geometric tensor (QGT) spin spectroscopy**.

![Complete 35-cut classification of the eight-qubit solid and 8-edge slot-pair rank-4 parity graph](docs/media/fig1_35cuts_parity.png)

- **Interactive Zero-CDN Browser Observatory:** <https://0thernes.github.io/pauli-doily-bridge/>
  - [Lab 1: 5-Fold Two-Qubit Doily & Peres–Mermin Fixed-Answer Explorer](https://0thernes.github.io/pauli-doily-bridge/doily-bridge.html)
  - [Lab 2: All 35 Eight-Qubit Splits, Plate 1 PPIG Sections & Live Moonlab WASM](https://0thernes.github.io/pauli-doily-bridge/splits-and-replay.html)
  - [Lab 4: Metod Saniga's Three Four-Qubit Plates & Live Moonlab WASM (1,890 Contexts)](https://0thernes.github.io/pauli-doily-bridge/saniga-geometries.html)
  - [Lab 3: Tsotchke 30-Repo Bridge, Grouping Pilot & QGT Spectroscopy](https://0thernes.github.io/pauli-doily-bridge/tsotchke-bridge.html)
  - [Interactive Lean 4.35.0 Dependency Blueprint](https://0thernes.github.io/pauli-doily-bridge/blueprint/)
- **Compiled AMS-LaTeX White Paper (`v1.2.0`, 0 warnings, `0.00 pt` overfull):** [`dist/Donahue_2026_pauli_doily_bridge.pdf`](./dist/Donahue_2026_pauli_doily_bridge.pdf) · [Clean-room arXiv tarball](./dist/arxiv_submission.tar.gz)

> **Status & Honest Verification Boundary:** This repository and white paper (`v1.2.0`) are independent open-source research artifacts (**not externally peer reviewed**). All Moonlab WebAssembly and QGTL replays execute on classical CPU hardware using pinned upstream artifacts; no physical quantum processor or quantum computational advantage is claimed. See [`LIMITATIONS.md`](./LIMITATIONS.md), [`CLAIMS.md`](./CLAIMS.md), and [`docs/reviews/10-pass-adversarial-review.md`](./docs/reviews/10-pass-adversarial-review.md).

---

## Quickstart

Clone and verify the core invariants in under 10 seconds:

```bash
git clone https://github.com/0thernes/pauli-doily-bridge.git
cd pauli-doily-bridge
pip install -r requirements.lock.txt
PYTHONPATH=src python examples/quickstart_demo.py
PYTHONPATH=src pytest -v tests/test_bridge.py
```

Or run the entire multi-engine verification stack with one command via [`justfile`](./justfile):

```bash
just test        # Quickstart, naive brute-force oracle, pytest + Hypothesis, README axiom guard, BibTeX audit
just reproduce   # Full Lean 4.35.0 + Safe Rust + ISO C11 (ASan/UBSan/fuzz) + Moonlab WASM + 6/6 mutants + PDF + timestamps
```

---

## Usage & Examples

- **Python Exact Oracle (`examples/quickstart_demo.py`):** Computes the two-qubit doily `W(3,2)`, all 35 balanced `4+4` cuts, and canonical FNV-1a digest `2d6e76ef4b00f0e0`.
- **Independent Naive Reference Oracle:** `python reference/naive_oracle.py` (zero shared imports from `pauli_doily_bridge`, explicit `Z[i]` matrix multiplication).
- **Live Moonlab WebAssembly Replay:** `node scripts/replay_moonlab_wasm.mjs` (`3,960` circuits, `31,680` probs across 33 doilies, max diff `1.11e-15`) and `node scripts/replay_saniga_plates_wasm.mjs` (`3,780` circuits, `30,240` probs across Saniga's 3 four-qubit plates, max diff `9.99e-16`, wrong-parity mass `0.0`).
- **Safe Rust Verifier:** `cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- --json`
- **Strict ISO C11 Verifier & Sanitizers:** `cd c && make test && make sanitize` (`-Werror -Wpedantic`, ASan/UBSan + `100,000` fuzz iterations; optional `make libfuzzer`).
- **Surgical Mutation Suite:** `PYTHONPATH=src:. python scripts/mutate.py` (kills `6/6 = 100.0%` isolated mutants on `src/pauli_doily_bridge/oracle.py`).
- **Lean 4.35.0 Multi-Kernel Audit:**
  ```bash
  cd lean && lake build && lake build PalomarChallenge \
    && lake env lean VerifyAxioms.lean \
    && lake env leanchecker --fresh PalomarSolution \
    && lake env leanchecker-paranoid --fresh PalomarSolution
  # On Linux with bubblewrap (all 6 independent proof checkers):
  lake check --paranoid && lake comparator --config comparator.json --paranoid
  ```

---

## Key Verified Results

1. **All 5 Formal Bridge Challenges Closed (`QCB-001`–`QCB-005`) in Zero-Mathlib Lean 4.35.0:**
   - **`QCB-001` (`PauliAlgebra.lean`, `T1a`–`T1f`):** Exact `2 × 2` Gaussian-integer matrix derivation of single-qubit and arbitrary-width `n`-qubit Pauli multiplication, commutation symmetry, real-phase parity, and triple-sign symmetry.
   - **`QCB-004` (`DoilyContextuality.lean`, `T2a`–`T2d`):** Pure-kernel proof of `d = 3` for the two-qubit doily `W(3,2) ≅ GQ(2,2)` via its 4-uniform cover by all 10 embedded odd-parity Peres–Mermin grids (`4 * misses ≥ 10 → misses ≥ 3`, replacing external `bv_decide`/LRAT), plus exact optimal sheet count `16 × 40 = 640` out of `2^15 = 32,768` via the `GF(2)^4` gauge quotient.
   - **`QCB-002` (`EightQubitSplits.lean`, `T3a`–`T3e`):** Complete classification of all **35 balanced `4+4` cuts** of the eight-qubit totally isotropic real `PG(3,2)` solid `⟨ZZZIXZIX, IXIXXIXZ, IXYIXYIZ, XZXZYIIY⟩ ⊂ Q⁺(15,2)`:
     - Pairing-matrix symmetry `Ω_L = Ω_R` across all 35 cuts,
     - Exact alternating-rank census **`{0: 1, 2: 18, 4: 16}`** (unique rank-0 cut `1278|3456` with 35 projected lines; 18 rank-2 cuts with 19 projected lines),
     - Exact 8-edge slot-pair parity law characterizing all 16 rank-4 cuts,
     - Full kernel certification of **all 32 projected four-qubit linear doilies** (`480` signed four-qubit contexts): every half is a genuine `GQ(2,2)` doily with exact **`d = 3`** and **`640` optimal sheets**, and exact negative-line distribution **`{3: 3, 5: 16, 7: 13}`** (revealing three minimal-negativity four-qubit doilies `4678`, `1358`, `1458` alongside `1236|4578` `(7,5)` and `1678|2345` `(5,7)`).
   - **`QCB-003` (`BridgeContracts.lean`, `T4a`–`T4d`):** Formal DIMACS 4-clause CNF parity equivalence, exact 8-outcome Born joint-probability wrong-parity-zero & normalization law, discrete spectral Cauchy–Schwarz bound `M_{-1}^2 ≤ M_0 · g` for the quantum geometric tensor, and formal proofs of audited CHSH Bell-test angle and standard-error bounds.
   - **`QCB-005` (`SanigaGeometries.lean`, `T5a`–`T5d`):** Pointwise `Q⁺(7,2)` quadric isometry `q_4(u_L) = q_4(u_R)` splitting all 16 rank-4 cuts into **12 hyperbolic Peres–Mermin grid cuts `Q⁺(3,2)`** (including `1236|4578`) vs. **4 elliptic ovoid cuts `Q⁻(3,2)`** (including `1678|2345` and `1235|4678`), `0` cones; plus exact kernel formalization of Metod Saniga's three four-qubit plates: **Plate 1** (`ppig_bw.pdf`, 15-fold Singer-cycle bijection onto all 135 points of `Q⁺(7,2)`), **Plate 2** (`linear-troily-heptad.pdf`, 4Q Conwell heptad `W(5,2)` [63 pts, 315 lines], 5 dotted-triangle laws, and embedded 35-pt / 105-line Klein quadric `Q⁺(5,2)`), and **Plate 3** (`octad-of-troilies2.pdf`, 9-PPIG octad of 8 troilies around `YZYZ` [71 pts] with exact multiplicity partition `{0: 35, 1: 840, 2: 420, 3: 280}`).
   - **Statement Fidelity:** Line-by-line mapping, 5 constructive non-vacuity witnesses, and 8 adversarial refutations documented in [`lean/STATEMENT_FIDELITY.md`](./lean/STATEMENT_FIDELITY.md).

2. **Six-Layer, Five-Engine Bit-Identical Cross-Verification (`2d6e76ef4b00f0e0`):**

| Engine | Scope Verified | Primary Assurance | Canonical Digest / Audit |
|---|---|---|---|
| **Lean 4.35.0** (`lean/`) | `QCB-001`–`QCB-005` (38 audited decls, 24 Palomar targets) | Strictly `[propext, Quot.sound]`, 0 Mathlib, 0 `Classical.choice` | 6 independent kernels + live `sorry`/axiom tamper gate |
| **Safe Rust** (`rust/`) | 2Q doily + 35 cuts + 32×32,768 sheets + mutations | `#![forbid(unsafe_code)]`, `clippy -D warnings`, 0 deps, 3-OS CI | `2d6e76ef4b00f0e0` |
| **ISO C11** (`c/`) | 2Q doily + 35 cuts + 32 projected doilies + 100k fuzz + libFuzzer | `-std=c11 -Werror -Wpedantic -Wconversion -Wshadow`, ASan/UBSan | `2d6e76ef4b00f0e0` |
| **Python + NumPy + Naive Oracle** (`src/`, `reference/`) | 33 doilies (`31,680` dense probs) + `QCB-005` 3-plate checks | Norm err `4.44e-16`; Hypothesis; naive oracle; 6/6 mutants killed | `2d6e76ef4b00f0e0` |
| **Moonlab WASM 1.2.1** (`scripts/`) | `7,740` live Clifford circuits (`60,280` gates; `61,920` probs: 33 doilies + Saniga Plates 1–3) | Max diff `1.11e-15` (doilies) / `9.99e-16` (Saniga plates); wrong-parity `0`; all sign-flip & wire-swap controls caught | `2d6e76ef4b00f0e0` |

---

## Verbatim Lean 4.35.0 `#print axioms` Audit

Checked directly via `lake env lean VerifyAxioms.lean` (verified automatically by `scripts/check_readme_axioms.py` in CI). All 38 declarations depend strictly on a subset of `[propext, Quot.sound]` — **zero `Classical.choice`**, **zero `sorryAx`**, **zero `Lean.ofReduceBool` / `Lean.trustCompiler`**.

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
'PauliDoilyBridge.Palomar.prove_t5a' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t5b' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t5c' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t5d' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_all_bridge_theorems' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.SanigaGeometries.encode4_bridge_sound' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv1_pauli_triple_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv2_doily_optimal_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv3_metod_two_splits_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv4_bridge_contracts_witness' does not depend on any axioms
'PauliDoilyBridge.NonVacuity.nv5_saniga_three_plates_witness' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv1_doily_not_ge_4' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv2_pm_square_not_ge_2' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv3_wrong_sign_mutation_rejected' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv4_rank0_cut_not_doily' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv5_rank2_cut_not_doily' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv6_dimacs_rejects_wrong_parity' does not depend on any axioms
'PauliDoilyBridge.AdversarialTests.adv7_cauchy_schwarz_tight_single_gap' does not depend on any axioms
'PauliDoilyBridge.AdversarialTests.adv8_saniga_noncommuting_offset_and_no_cone_cut' depends on axioms: [propext]
```

---

## Author, Provenance & Dual Licensing

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`).
- **Cryptographic Provenance:** SHA-256 manifests ([`MANIFEST.sha256`](./MANIFEST.sha256), [`data/MANIFEST.sha256`](./data/MANIFEST.sha256)), DigiCert RFC 3161 trusted timestamp (`data/MANIFEST.sha256.tsr`), 3-calendar Bitcoin OpenTimestamps proof (`data/MANIFEST.sha256.ots`), GitHub Actions SLSA build provenance attestations, and Software Heritage archival.
- **Dual Licensing:** Source code is licensed under **Apache-2.0** ([`LICENSE`](./LICENSE)); manuscript prose, figures, and documentation are licensed under **CC-BY-4.0** ([`LICENSE-DOCS`](./LICENSE-DOCS)); vendored `tsotchke/moonlab` WebAssembly artifacts (`cd3b2347`) retain their upstream **MIT** license ([`THIRD_PARTY_NOTICES.md`](./THIRD_PARTY_NOTICES.md)).
- **AI Assistance Disclosure:** AI coding and proof-engineering assistants (Anthropic Claude, OpenAI Codex, and Google Gemini/Antigravity) were used under the author's direction; every formal theorem is machine-checked independently across six Lean 4.35.0 kernels and five executable engines, and the author takes full responsibility for all content.
