# Changelog

All notable changes to `pauli-doily-bridge` are documented in this file.

## [1.0.0] — 2026-12-02

### Added
- **Lean 4.35.0 Formal Suite (`lean/`):** Closed all four open bridge challenges (`QCB-001`–`QCB-004`)
  with 19 core theorems, Palomar Comparator umbrella target (`comparator.json`), 4 non-vacuity witnesses,
  and 7 adversarial sharpness/mutation refutations (31 audited declarations strictly within `[propext, Quot.sound]`,
  zero `Classical.choice`, zero `sorry`, zero Mathlib, verified by `leanchecker --fresh` and `leanchecker-paranoid --fresh`).
- **Four Executable Cross-Verification Engines:** Safe Rust (`#![forbid(unsafe_code)]`), strict ISO C11
  (`-Werror -Wpedantic`, ASan/UBSan + 100,000-iteration fuzz), Python/NumPy dense $2^n\times 2^n$ projectors
  with Hypothesis property suite, and live Clifford-diagonalized execution in pinned Tsotchke Moonlab
  WebAssembly 1.2.1 (`cd3b2347`) across all 33 certified doilies (495 signed contexts × 8 pure states = 3,960 circuits
  = 31,680 joint Born probabilities, max diff `1.11e-15`, exact zero wrong-parity mass).
- **Complete 35-Cut Eight-Qubit Solid Classification:** Proved pairing symmetry `Ω_L = Ω_R`, rank histogram
  `{0: 1, 2: 18, 4: 16}`, 8-edge slot-pair parity law, and exact negative-line distribution `{3: 3, 5: 16, 7: 13}`
  across all 32 projected four-qubit linear doilies.
- **Zero-CDN Interactive Browser Observatory (`site/`):** Unified GitHub Pages hub with Doily/Peres–Mermin lab,
  35-Cut + Live Moonlab WASM lab, Tsotchke 30-repo & QGT spectroscopy lab, and interactive Lean 4 Blueprint.
- **AMS-LaTeX White Paper (`paper/` → `dist/`):** 8-page, 0-warning, `0.00 pt`-overfull publication PDF and
  clean-room arXiv tarball (`dist/arxiv_submission.tar.gz`).
