# Pauli–Doily–Moonlab Bridge (`pauli-doily-bridge`)

[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Live Observatory](https://img.shields.io/badge/Live_Observatory-GitHub_Pages-0f5c64)](https://0thernes.github.io/pauli-doily-bridge/)
[![Lean 4.35.0](https://img.shields.io/badge/Lean_4.35.0-6_Kernels_(0_Mathlib)-1b6b3a)](./lean/)
[![License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](./LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/Paper_%26_Docs-CC--BY--4.0-lightgrey.svg)](./LICENSE-DOCS)

Machine-checked **Lean 4.35.0** formalization (zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `bv_decide`/`native_decide`, **68/68 declarations strictly within `[propext, Quot.sound]`**, **43 Palomar targets** replayed across **6 independent proof kernels**) and five-engine computational verification bridging **All-$N$ finite-geometry Pauli contextuality** (`W(3,2) ≅ GQ(2,2)`, the All-$N$ Linear Parity Lock, exhaustive 3Q `1,344` & 4Q `1,462,272` doily censuses proving the **4-qubit `{10, 12}` lacunary gap**, the All-$n$ Universal Real-Solid Zero-Cone Theorem, all 35 balanced `4+4` cuts of the eight-qubit real `PG(3,2)` solid on `Q⁺(15,2)`, Metod Saniga's three four-qubit plates, the **complete 960-ovoid `Q⁺(7,2)` split classification & `AG(2,3)` embeddings**, the **$S_{10}$ Decad hyperbolic nonad geometry & universal `css_sign` `1,365` barrier across all `130,560` nonads**, and the **exact four-qubit quasi-quadric contextuality degrees `d(K_95)=55`, `d(K_103)=107`, `d(S_B^(4))=123` [`+64` above spectral floor `59`], and `d(S_B^+)=127`** via carry-free `GF(2)` parity-circuit packing duality) with **live Tsotchke Moonlab WebAssembly 1.2.1 simulation** (guarded by a 6-probe WASM32 struct-offset ABI canary), **Algorithm 6.2 spread-optimal Hamiltonian measurement grouping** (`W(3,2)`, Plates 1–2, molecular `H₂` STO-3G, and 4-spin AF Heisenberg ring), and **quantum geometric tensor (QGT) spin spectroscopy**.

![Complete 35-cut classification of the eight-qubit solid and 8-edge slot-pair rank-4 parity graph](docs/media/fig1_35cuts_parity.png)

- **Interactive Zero-CDN Browser Observatory:** <https://0thernes.github.io/pauli-doily-bridge/>
  - [Lab 6 (New in v2.1.0): All 960 `Q⁺(7,2)` Ovoid Splits, `AG(2,3)` Plates & Live `Cl₉` Moonlab WASM](https://0thernes.github.io/pauli-doily-bridge/ovoid-splits.html)
  - [Lab 5: All 10 Doily Classes (`n⁻ = 3..12`, incl. 5Q Anti-Doily), 4Q `{10, 12}` Gap & Algorithm 6.2 Spreads](https://0thernes.github.io/pauli-doily-bridge/frontier-doilies.html)
  - [Lab 4: Metod Saniga's Three Four-Qubit Plates & Live Moonlab WASM (1,890 Contexts)](https://0thernes.github.io/pauli-doily-bridge/saniga-geometries.html)
  - [Lab 2: All 35 Eight-Qubit Splits, Plate 1 PPIG Sections & Live Moonlab WASM](https://0thernes.github.io/pauli-doily-bridge/splits-and-replay.html)
  - [Lab 1: 5-Fold Two-Qubit Doily & Peres–Mermin Fixed-Answer Explorer](https://0thernes.github.io/pauli-doily-bridge/doily-bridge.html)
  - [Lab 3: Tsotchke 30-Repo Bridge, Grouping Pilot & QGT Spectroscopy](https://0thernes.github.io/pauli-doily-bridge/tsotchke-bridge.html)
  - [Interactive Lean 4.35.0 Dependency Blueprint (42 Theorems + 68 Audited Declarations)](https://0thernes.github.io/pauli-doily-bridge/blueprint/)
- **Compiled AMS-LaTeX White Paper (`v2.3.0`, 0 warnings, `0.00 pt` overfull):** [`dist/Donahue_2026_pauli_doily_bridge.pdf`](./dist/Donahue_2026_pauli_doily_bridge.pdf) · [Clean-room arXiv tarball](./dist/arxiv_submission.tar.gz)

> **Status & Honest Verification Boundary:** This repository and white paper (`v2.3.0`) are independent open-source research artifacts (**not externally peer reviewed**). All Moonlab WebAssembly and QGTL replays execute on classical CPU hardware using pinned upstream artifacts; no physical quantum processor or quantum computational advantage is claimed. See [`LIMITATIONS.md`](./LIMITATIONS.md), [`CLAIMS.md`](./CLAIMS.md), and [`docs/reviews/10-pass-adversarial-review.md`](./docs/reviews/10-pass-adversarial-review.md).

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
- **Live Moonlab WebAssembly Replays (with Pre-Flight 6-Probe WASM32 ABI Canary):**
  - `node scripts/replay_moonlab_wasm.mjs` (`3,960` circuits, `31,680` probs across 33 doilies, max diff `1.11e-15`)
  - `node scripts/replay_saniga_plates_wasm.mjs` (`3,780` circuits, `30,240` probs across Saniga's 3 four-qubit plates, max diff `9.99e-16`)
  - `node scripts/replay_frontier_moonlab_wasm.mjs` (`450` circuits, `3,600` probs across all 10 doily classes `n⁻ = 3..12` incl. 5Q anti-doily `n⁻ = 12`, max diff `6.11e-16` + Algorithm 6.2 spread/clique grouping on `W(3,2)`, Plates 1–2, `H₂` STO-3G, and 4-spin AF Heisenberg)
  - `node scripts/replay_ovoid_splits_moonlab_wasm.mjs` (all `960` ovoids, FNV-1a `71b3bb10bddb0341`; `36` Metod PM lines × `3` states = `108` circuits, `864` probs, `maxErr = 2.22e-16`; `8` triple-grid `Cl₉` 8-rotation Givens cascades `<H> = 3.0` vs. `2√2`, `maxCascadeErr = 2.66e-15`; plus `1|3` analytical boundary)
- **Safe Rust Verifier (incl. 1,462,272-doily 4Q census & 960-ovoid Bron–Kerbosch census):** `cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- --json`
- **Strict ISO C11 Verifier & Sanitizers (incl. 1.46M 4Q census, 960 ovoids + 100k fuzz):** `cd c && make test && make sanitize` (`-Werror -Wpedantic -Wconversion -Wshadow`, ASan/UBSan).
- **Surgical Mutation Suite:** `PYTHONPATH=src:. python scripts/mutate.py` (kills `6/6 = 100.0%` isolated mutants on `src/pauli_doily_bridge/oracle.py`).
- **Lean 4.35.0 Multi-Kernel Audit:**
  ```bash
  cd lean && lake build && lake build PalomarChallenge \
    && lake env lean VerifyAxioms.lean \
    && lake env leanchecker --fresh PalomarSolution \
    && lake env leanchecker-paranoid --fresh PalomarSolution
  # On Linux with bubblewrap (all 6 independent proof checkers, 43 Palomar targets):
  lake check --paranoid && lake comparator --config comparator.json --paranoid
  ```

---

## Key Verified Results

1. **All 10 Formal Bridge Challenges Closed (`QCB-001`–`QCB-010`) in Zero-Mathlib Lean 4.35.0:**
   - **`QCB-001` (`PauliAlgebra.lean`, `T1a`–`T1f`):** Exact `2 × 2` Gaussian-integer matrix derivation of single-qubit and arbitrary-width `n`-qubit Pauli multiplication, commutation symmetry, real-phase parity, and triple-sign symmetry.
   - **`QCB-004` (`DoilyContextuality.lean`, `T2a`–`T2d`):** Pure-kernel proof of `d = 3` for the two-qubit doily `W(3,2) ≅ GQ(2,2)` via its 4-uniform cover by all 10 embedded odd-parity Peres–Mermin grids (`4 * misses ≥ 10 → misses ≥ 3`), plus exact optimal sheet count `16 × 40 = 640` out of `2^15 = 32,768` via the `GF(2)^4` gauge quotient.
   - **`QCB-002` (`EightQubitSplits.lean`, `T3a`–`T3e`):** Complete classification of all **35 balanced `4+4` cuts** of the eight-qubit totally isotropic real `PG(3,2)` solid `⟨ZZZIXZIX, IXIXXIXZ, IXYIXYIZ, XZXZYIIY⟩ ⊂ Q⁺(15,2)`: pairing symmetry `Ω_L = Ω_R`, exact rank census `{0: 1, 2: 18, 4: 16}`, exact 8-edge slot-pair parity law, and full certification of all 32 projected four-qubit linear doilies (`d = 3`, `640` optima, negative-line histogram `{3: 3, 5: 16, 7: 13}`).
   - **`QCB-003` (`BridgeContracts.lean`, `T4a`–`T4d`):** Formal DIMACS 4-clause CNF parity equivalence, exact 8-outcome Born joint-probability wrong-parity-zero & normalization law, discrete spectral Cauchy–Schwarz bound `M_{-1}^2 ≤ M_0 · g`, and audited CHSH bounds.
   - **`QCB-005` (`SanigaGeometries.lean`, `T5a`–`T5d`):** Pointwise `Q⁺(7,2)` quadric isometry `q_4(u_L) = q_4(u_R)` splitting all 16 rank-4 cuts into 12 hyperbolic grids `Q⁺(3,2)` vs. 4 elliptic ovoids `Q⁻(3,2)` (`0` cones); plus Metod Saniga's three four-qubit plates: **Plate 1** (`ppig_bw.pdf`, 15-fold Singer-cycle bijection onto 135 pts of `Q⁺(7,2)`), **Plate 2** (`linear-troily-heptad.pdf`, 4Q Conwell heptad `W(5,2)` [63 pts, 315 lines], 5 dotted-triangle products, and 35-pt/105-line Klein quadric `Q⁺(5,2)`), and **Plate 3** (`octad-of-troilies2.pdf`, 9-PPIG octad of 8 troilies around `YZYZ` with multiplicity `{0: 35, 1: 840, 2: 420, 3: 280}` — whose exact contextuality degree is closed to exact `308` in companion repo [`pauli-contextuality-lab v3.6.0`](https://github.com/0thernes/pauli-contextuality-lab)).
   - **`QCB-006` (`UniversalDoilies.lean`, `T6a`–`T6d`):** Exact 10-line `GQ(2,2)` coboundary inversion (`d = 3`, `640` optima, `3 ≤ n⁻ ≤ 12`), **All-`N` Linear Parity Lock** (`n⁻ ∈ {3, 5, 7, 9, 11}` always odd for every `N`-qubit linear doily), All-`N` quadratic-twist coboundary law & parity rupture (`N = 3`: `4, 6`; `N = 4` linear: `11`; `N = 5`: `10` and maximal **anti-doily** `12`), and pure-kernel exhaustive 3Q (`336` lin / `1,008` quad) and 4Q (`91,392` lin / `1,370,880` quad) censuses proving the exact **4-qubit `{10, 12}` lacunary gap**.
   - **`QCB-007` (`UniversalRealSolids.lean`, `T7a`–`T7c`):** Universal All-`n` real-solid factorization (`Ω_L = Ω_R`, `q_L = q_R`, `s_L s_R = s_full`), **All-`n` Zero-Cone Theorem** (every linear doily's real section is strictly `Q⁺(3,2)` `(9,6)` or `Q⁻(3,2)` `(5,0)` — zero cones ever, eliminating `LIMITATIONS.md` #3), and constructive Spread-Optimal Commuting Measurement Clique Covers (`W(3,2)`: `5` lines; Plate 2 `W(5,2)`: `9` `PG(2,2)` planes; Plate 1 `Q⁺(7,2)`: `9` `PG(3,2)` solids).
   - **`QCB-008` (`OvoidSplitsAG23.lean`, `T8a`–`T8d`):** Answering Metod Saniga's Dec 5, 2026 problem completely across all `960` ovoids of `Q⁺(7,2)` and `2,880` bipartitions: unique-symmetric-grid pole rigidity (`6+6 > 10`), universal `AG(2,3)` embedding of all `216` `(Grid, Grid)` splits, exact `O⁺(8,2)` count `960 = 13` pairwise-disjoint `B₄`-orbits, **Zero-Two Gap (`[760, 192, 0, 8]`)**, exact `3 : 27 : 9 : 1` 4-type split taxonomy (`216 G`, `1,944 T1`, `648 T2`, `72 T3` with `Q⁻(3,2) × 6-pt` complement), all `8` triple-grid ovoids (`O₄` = Metod's exact Dec 5 PDF ovoid), **4-Line `YYYY`-Pencil Theorem** (`4` shared lines, `28` union), two complementary **4-ovoid spreads** (`33` pts, `0` commuting lines), Metod's `36` Peres–Mermin lines, and symbolic `Cl₉` cross-term cancellation (`H_O² = 9I`, `8 < 9`).
   - **`QCB-009` (`NonadS10Decad.lean`, `T9a`–`T9d`):** Answering Metod Saniga's Dec 7, 2026 nonad correspondence completely in pure zero-`Classical.choice` Lean 4.35.0: explicit `S₁₀` Decad bijection `W(7,2) = D(45) ⊔ U(210)` with universal symplectic pairing `ω₄(S,T) = |S∩T| mod 2`, `4,725 = 1,575 + 3,150` nonad lines + `630 M`, `10` contained hyperbolics `Q₀..Q₉`, `120` punctured elliptic quadrics `E'_T` (`24`-uniform cover), `420` Peres–Mermin grids (`v(E'_{1,2}) ≥ 53`), `10`-section super-pigeonhole (`v(E') ≤ 251 → ∃ P, v(S_P) ≤ 89`), exact `2¹² = 4,096`-state `E_M` bounds `[27, 99]`, attaining witness `nineQuadricsOptFn` (`(238, 476, 882)`, `1,358` nonad misses, `E'_{0,3,4} = 252`, 8-step FWHT `120`-quadric histogram `{252:1, 267:14, 270:42, 273:42, 276:21}`), and algebraic `GL(4,2) ⋊ C₂` invariance proving the **universal `css_sign` `1,365` barrier** across all `130,560 = 136 × 960` nonads (`9,600@1365`, `33,600@1379`, `67,200@1391`, `20,160@1415`), matching Rust, C11, and Python on digest `d5f1cc0e2ca7c449` (companion `19`-orbit `W(5,2)` SDP closure of `d(E') = 252` / `d(ℒ_{9Q}) ≥ 1,260` lives in [`pauli-contextuality-lab v3.9.0`](https://github.com/0thernes/pauli-contextuality-lab); `[1,260, 1,358]` remains open).
   - **`QCB-010` (`QuasiQuadricExact.lean`, `QuasiQuadricExactData.lean`, `T10a`–`T10d`):** Pure zero-`Classical.choice` carry-free base-`2^20` `GF(2)` negative-parity-circuit packing soundness (`parity_circuit_packing_lower_bound`) closing all four residual four-qubit quasi-quadric brackets to exact equalities: `d(K_95) = 55` (`95` pts, `635` lines, `D = 100`, `sumW = 5,423 > 5,400`, `150` circuits), `d(K_103) = 107` (`103` pts, `759` lines, `D = 240`, `sumW = 25,441 > 25,440`, `478` circuits), `d(S_B^(4)) = 123` (`135` pts, `1,063` lines, `D = 360`, `sumW = 44,010 > 43,920`, `517` circuits — exceeding its universal spectral floor `59` by `+64` contexts), and `d(S_B^+) = 127` (`143` pts, `1,219` lines, `D = 240`, `sumW = 30,254 > 30,240`, `462` circuits), matching Safe Rust, ISO C11 (ASan/UBSan), and Python bit-exactly on canonical 64-bit FNV-1a parity digest `6dd2e4a1bc9d39bd`.
   - **Statement Fidelity:** Line-by-line mapping, 9 constructive non-vacuity witnesses, and 14 adversarial refutations documented in [`lean/STATEMENT_FIDELITY.md`](./lean/STATEMENT_FIDELITY.md).

2. **Six-Layer, Five-Engine Bit-Identical Cross-Verification (`2d6e76ef4b00f0e0`, `6f9838ae5dbc90c6`, `71b3bb10bddb0341`, `d5f1cc0e2ca7c449` & `6dd2e4a1bc9d39bd`):**

| Engine | Scope Verified | Primary Assurance | Canonical / Frontier / Ovoid / Nonad / QQ Digests |
|---|---|---|---|
| **Lean 4.35.0** (`lean/`) | `QCB-001`–`QCB-010` (68 audited decls, 43 Palomar targets) | Strictly `[propext, Quot.sound]`, 0 Mathlib, 0 `Classical.choice` | 6 independent kernels + live `sorry`/axiom tamper gate |
| **Safe Rust** (`rust/`) | 33 doilies + 1.46M 4Q census + 960 ovoids + `QCB-009` nonad + `QCB-010` 4 QQ certs | `#![forbid(unsafe_code)]`, `clippy -D warnings`, 0 deps, 3-OS CI | `2d6e76ef` · `6f9838ae` · `71b3bb10` · `d5f1cc0e` · `6dd2e4a1bc9d39bd` |
| **ISO C11** (`c/`) | 33 doilies + 1.46M 4Q + 960 ovoids + `QCB-009` + `QCB-010` 4 QQ certs + 100k fuzz | `-std=c11 -Werror -Wpedantic -Wconversion -Wshadow`, ASan/UBSan | `2d6e76ef` · `6f9838ae` · `71b3bb10` · `d5f1cc0e` · `6dd2e4a1bc9d39bd` |
| **Python + NumPy + Naive Oracle** (`src/`, `reference/`) | 33 doilies (`31,680` dense probs) + `QCB-005`–`QCB-010` checks + tamper controls | Norm err `4.44e-16`; Hypothesis; naive oracle; 6/6 mutants killed | `2d6e76ef` · `71b3bb10` · `d5f1cc0e` · `6dd2e4a1bc9d39bd` |
| **Moonlab WASM 1.2.1** (`scripts/`) | 6-probe ABI canary + `8,298` live circuits (`66,384` probs: doilies, plates, 10 classes, 36 Metod PM lines) + `8` `Cl₉` Givens cascades + Alg. 6.2 spreads | ABI canary `6/6`; max diff `≤ 1.11e-15` (`2.22e-16` on 36 PM lines); wrong-parity `0`; all controls caught | `2d6e76ef` · `71b3bb10` |

---

## Verbatim Lean 4.35.0 `#print axioms` Audit

Checked directly via `lake env lean VerifyAxioms.lean` (verified automatically by `scripts/check_readme_axioms.py` in CI). All 68 declarations depend strictly on a subset of `[propext, Quot.sound]` — **zero `Classical.choice`**, **zero `sorryAx`**, **zero `Lean.ofReduceBool` / `Lean.trustCompiler`**.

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
'PauliDoilyBridge.Palomar.prove_t6a' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t6b' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t6c' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t6d' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t7a' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t7b' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t7c' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t8a' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t8b' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t8c' depends on axioms: [propext]
'PauliDoilyBridge.Palomar.prove_t8d' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t9a' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t9b' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t9c' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t9d' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t10a' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t10b' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t10c' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_t10d' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.Palomar.prove_all_bridge_theorems' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.SanigaGeometries.encode4_bridge_sound' depends on axioms: [propext]
'PauliDoilyBridge.UniversalDoilies.sym4_preserves_comm_and_sign' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.NonVacuity.nv1_pauli_triple_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv2_doily_optimal_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv3_metod_two_splits_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv4_bridge_contracts_witness' does not depend on any axioms
'PauliDoilyBridge.NonVacuity.nv5_saniga_three_plates_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv6_universal_doilies_and_real_solids_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv7_saniga_ovoid_ag23_and_t3_witness' depends on axioms: [propext]
'PauliDoilyBridge.NonVacuity.nv8_nonad_decad_and_witness' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.NonVacuity.nv9_quasi_quadric_exact_witness' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv1_doily_not_ge_4' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv2_pm_square_not_ge_2' depends on axioms: [propext, Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv3_wrong_sign_mutation_rejected' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv4_rank0_cut_not_doily' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv5_rank2_cut_not_doily' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv6_dimacs_rejects_wrong_parity' does not depend on any axioms
'PauliDoilyBridge.AdversarialTests.adv7_cauchy_schwarz_tight_single_gap' does not depend on any axioms
'PauliDoilyBridge.AdversarialTests.adv8_saniga_noncommuting_offset_and_no_cone_cut' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv9_linear_parity_lock_even_impossible_and_4q_gap_10_12' depends on axioms: [propext,
 Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv10_all_n_no_degenerate_cone_and_spread_sharp' depends on axioms: [propext,
 Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv11_zero_double_grid_ovoids_and_asymmetric_grid_obstruction' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv12_t3_not_ag23_and_33pt_zero_lines' depends on axioms: [propext]
'PauliDoilyBridge.AdversarialTests.adv13_nonad_em_not_le_26_and_css_not_le_1364' depends on axioms: [propext,
 Quot.sound]
'PauliDoilyBridge.AdversarialTests.adv14_quasi_quadric_sharp_refutations' depends on axioms: [propext, Quot.sound]
```

---

## Author, Provenance & Dual Licensing

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`).
- **Cryptographic Provenance:** SHA-256 manifests ([`MANIFEST.sha256`](./MANIFEST.sha256), [`data/MANIFEST.sha256`](./data/MANIFEST.sha256)), DigiCert RFC 3161 trusted timestamp (`data/MANIFEST.sha256.tsr`), 3-calendar Bitcoin OpenTimestamps proof (`data/MANIFEST.sha256.ots`), GitHub Actions SLSA build provenance attestations, and Software Heritage archival.
- **Dual Licensing:** Source code is licensed under **Apache-2.0** ([`LICENSE`](./LICENSE)); manuscript prose, figures, and documentation are licensed under **CC-BY-4.0** ([`LICENSE-DOCS`](./LICENSE-DOCS)); vendored `tsotchke/moonlab` WebAssembly artifacts (`cd3b2347`) retain their upstream **MIT** license ([`THIRD_PARTY_NOTICES.md`](./THIRD_PARTY_NOTICES.md)).
- **AI Assistance Disclosure:** AI coding and proof-engineering assistants (Anthropic Claude, OpenAI Codex, and Google Gemini/Antigravity) were used under the author's direction; every formal theorem is machine-checked independently across six Lean 4.35.0 kernels and five executable engines, and the author takes full responsibility for all content.
