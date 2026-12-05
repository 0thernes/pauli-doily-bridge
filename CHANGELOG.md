# Changelog

All notable changes to `pauli-doily-bridge` are documented in this file.
This project follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [1.2.0] — 2026-12-04

### Added
- **Lean 4.35.0 Challenge `QCB-005` (`lean/PauliDoilyBridge/SanigaGeometries.lean`, `T5a`–`T5d`):** Zero-Mathlib, zero-`Classical.choice` pure-kernel formalization (`38/38` audited declarations strictly within `[propext, Quot.sound]`, `24` Palomar Comparator targets):
  - **`t5a_rank4_quadric_isometry`:** Proves exact pointwise `q_4(u_L) = q_4(u_R)` isometry across all 16 rank-4 balanced cuts of the eight-qubit real `PG(3,2)` solid, partitioning them into **12 hyperbolic Peres–Mermin grid cuts `Q⁺(3,2)`** (`9` real pts, `6` real lines, including `1236|4578`) and **4 elliptic ovoid cuts `Q⁻(3,2)`** (`5` real pts, `0` real lines, including `1678|2345` and `1235|4678`), with `0` degenerate cones.
  - **`t5b_saniga_heptad_linear_troily_and_klein_quadric`:** Formalizes Metod Saniga's Plate 2 four-qubit Conwell heptad `{YZIX, YXII, IZYZ, XIYX, YYYI, ZXZY, IYXX}` spanning `W(5,2)` (`63` pts, `315` lines: `118` neg, `197` pos), all 5 canonical dotted-triangle products (`IIXI, YZIY, IIIZ, XXII, XXXI`), orthogonal line `{IXXZ, ZYXI, ZZIZ}`, and embedded 35-pt / 105-line Klein quadric `Q⁺(5,2) = W(5,2) ∩ Q⁺(7,2)` (`37` neg, `68` pos).
  - **`t5c_saniga_ppig_exact_bijection`:** Formalizes Metod Saniga's Plate 1 15-fold Singer-cycle `PPIG` (`ppig_bw.pdf`), proving exact commutation at the 7 offsets `[0, 2, 3, 6, 8, 13, 14]` and exact multiplicity-1 bijection onto all `135` points of `Q⁺(7,2)`.
  - **`t5d_saniga_octad_nine_ppig_structure`:** Formalizes Metod Saniga's Plate 3 9-PPIG octad of 8 troilies (`octad-of-troilies2.pdf`), proving all 8 off-quadric poles sum to `YZYZ` (`71` collinear pts), each induces a 63-pt troily excluding `YZYZ`, and the `1,575` lines of `Q⁺(7,2)` partition by troily multiplicity into `{0: 35, 1: 840, 2: 420, 3: 280}`.
  - Added `nv5_saniga_three_plates_witness` (`NonVacuity.lean`) and `adv8_saniga_noncommuting_offset_and_no_cone_cut` (`AdversarialTests.lean`).
- **Live Tsotchke Moonlab WASM Replay Across All 3 Saniga Plates (`scripts/replay_saniga_plates_wasm.mjs`):** Executes all `1,890` distinct 4-qubit contexts (`1,575` Plate 1 `Q⁺(7,2)` + `315` Plate 2 `W(5,2)`) across 2 entangled states (`3,780` circuits, `28,392` Clifford gates, `30,240` joint Born probabilities, max abs error `9.99e-16`, wrong-parity mass `0`, plus sign-flip `L1 = 2.0`, wire-swap `273/315` contexts, and non-commuting negative controls).
- **Upgraded Interactive Browser Observatory (`site/`):**
  - **New Lab 4 (`site/saniga-geometries.html`):** Mounts all three exact Saniga four-qubit plates wired live to pinned in-browser `vendor/moonlab/moonlab.wasm` with single-context and full-plate WASM sweeps.
  - **Upgraded Lab 1 (`site/doily-bridge.html`):** Added interactive 5-fold Cremona–Richmond/Saniga doily canvas (`10` exact straight lines + `5` smooth symmetric arcs) synchronized with the 15 observable buttons and Peres–Mermin grid.
  - **Upgraded Lab 2 (`site/splits-and-replay.html`):** Added Plate 1 PPIG `Q⁺(7,2)` section viewer highlighting each rank-4 cut's exact `Q⁺(3,2)` grid or `Q⁻(3,2)` ovoid (`T5a`).

### Changed
- Expanded AMS-LaTeX white paper (`paper/main.tex`) with Section 6 (`Quadric-Isometry Dichotomy and Saniga's Four-Qubit Plates`, Theorem 6.1, Table 3) and updated Claims Ledger (`C1`–`C7`), Blueprint (`site/blueprint/index.html`), SHA-256 manifests, and RFC 3161 / OpenTimestamps proofs.

## [1.1.0] — 2026-12-03

### Added
- **Six-Kernel Lean 4.35.0 Palomar CI Verification:** Upgraded `.github/workflows/ci.yml` to replay all 20 Palomar Comparator targets (`lean/comparator.json`) inside `bubblewrap` through `lake check --paranoid` and `lake comparator --config comparator.json --paranoid` (all 6 independent proof kernels: `lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`), plus dual live `sorry` and custom-`axiom` tamper-rejection gates.
- **Expanded 14-Page AMS-LaTeX White Paper (`paper/main.tex` → `dist/Donahue_2026_pauli_doily_bridge.pdf`):** Full publication upgrade with canonical Notation Table (`Table 1`), complete mathematical proofs (including structural induction for `Theorem 2.2`, pure-kernel double-counting for `Theorem 3.3`, gauge-quotient orbit proof for `Theorem 3.5`, complementary pairing symmetry `Proposition 4.1`, product-sign factorization law `Proposition 4.3`, and Lagrange-identity Cauchy–Schwarz for `Theorem 5.1`), formal `Algorithm 5.2` (Symplectic Clifford Simultaneous Diagonalizer) and `Algorithm 5.3` (35-Cut Census & Canonical FNV-1a Digest), `Figure 4` (6-layer verification stack), Claims Ledger (`Table 3`), 14 live-verified references (Crossref/arXiv/retraction-free), CRediT, AI-contribution statement, COI, and dual licensing (Apache-2.0 code / CC-BY-4.0 prose), compiled with 0 warnings and 0.00 pt overfull.
- **Build Standard v1.2.0 & Playbook v1.3 Full 100.0% Hardening:**
  - Independent unoptimized brute-force reference oracle (`reference/naive_oracle.py`), isolated 6-mutant mutation test suite (`scripts/mutate.py`, 6/6 = 100% killed), C11 libFuzzer harness (`c/src/libfuzzer_doily.c`), and `examples/quickstart_demo.py`.
  - Cryptographic timestamping (`scripts/stamp_timestamps.py`) sealing `data/MANIFEST.sha256` with live DigiCert RFC 3161 (`.tsr`) and 3-calendar Bitcoin OpenTimestamps (`.ots`) proofs plus 1-byte negative tamper tests, SLSA build provenance attestations (`actions/attest-build-provenance@v2`), and release `SHA256SUMS`.
  - Complete governance, documentation, and agent-entry-point suite (`LICENSE-DOCS`, `NOTICE`, `.zenodo.json`, `ERRATA.md`, `SUPPORT.md`, `ROADMAP.md`, `UPGRADING.md`, `pyproject.toml`, `requirements.lock.txt`, `justfile`, `repo.yaml`, `repo-standard.schema.json`, `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `llms.txt`, `llms-full.txt`, `docs/{architecture,configuration,operations,faq,glossary,threat-model,run-log,verification}.md`, `docs/adr/0001-*.md`, `docs/reviews/10-pass-adversarial-review.md`, `.github/ISSUE_TEMPLATE/`, `.github/labels.tsv`, `.github/workflows/release.yml`, `docs/media/social-preview.svg`).

### Changed
- Upgraded `scripts/check_citations.py` to parse `paper/references.bib` dynamically with offline syntax/completeness verification and `--live` Crossref/arXiv/retraction auditing across all 14 entries.
- Upgraded `README.md`, `CLAIMS.md`, `REPLICATION.md`, and the `site/` browser observatory pages to `v1.1.0` with explicit falsification criteria (`B42`), replication log table (`B44`), and Statement-Fidelity references.

## [1.0.0] — 2026-12-02

### Added
- **Lean 4.35.0 Formal Suite (`lean/`):** Closed all four open bridge challenges (`QCB-001`–`QCB-004`) with 19 core theorems, Palomar Comparator umbrella target (`comparator.json`), 4 non-vacuity witnesses, and 7 adversarial sharpness/mutation refutations (31 audited declarations strictly within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`, zero Mathlib, verified by `leanchecker --fresh` and `leanchecker-paranoid --fresh`).
- **Four Executable Cross-Verification Engines:** Safe Rust (`#![forbid(unsafe_code)]`), strict ISO C11 (`-Werror -Wpedantic`, ASan/UBSan + 100,000-iteration fuzz), Python/NumPy dense $2^n\times 2^n$ projectors with Hypothesis property suite, and live Clifford-diagonalized execution in pinned Tsotchke Moonlab WebAssembly 1.2.1 (`cd3b2347`) across all 33 certified doilies (495 signed contexts × 8 pure states = 3,960 circuits = 31,680 joint Born probabilities, max diff `1.11e-15`, exact zero wrong-parity mass).
- **Complete 35-Cut Eight-Qubit Solid Classification:** Proved pairing symmetry `Ω_L = Ω_R`, rank histogram `{0: 1, 2: 18, 4: 16}`, 8-edge slot-pair parity law, and exact negative-line distribution `{3: 3, 5: 16, 7: 13}` across all 32 projected four-qubit linear doilies.
- **Zero-CDN Interactive Browser Observatory (`site/`):** Unified GitHub Pages hub with Doily/Peres–Mermin lab, 35-Cut + Live Moonlab WASM lab, Tsotchke 30-repo & QGT spectroscopy lab, and interactive Lean 4 Blueprint.
- **AMS-LaTeX White Paper (`paper/` → `dist/`):** 8-page, 0-warning, `0.00 pt`-overfull publication PDF and clean-room arXiv tarball (`dist/arxiv_submission.tar.gz`).
