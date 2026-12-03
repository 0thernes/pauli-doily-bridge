# Verification Run Log (`docs/run-log.md`)

Chronological audit trail of verified multi-engine runs, CI executions, timestamps, and releases (`B40`).

| Date (UTC) | Version | Scope / Action | Outcome | Evidence Anchor |
|---|---|---|---|---|
| 2026-12-02 | `v1.0.0` | Initial Lean 4.35.0 build (`31/31` decls strictly `[propext, Quot.sound]`), `leanchecker --fresh`, `leanchecker-paranoid --fresh` | PASS | `results/lean_axioms.txt` |
| 2026-12-02 | `v1.0.0` | 4-engine parity (Safe Rust, ISO C11 + ASan/UBSan + 100k fuzz, Python/NumPy dense projectors, live Moonlab WASM 1.2.1 `3,960` circuits) | PASS (`2d6e76ef4b00f0e0`, max diff `1.11e-15`) | `results/{rust_verify,c11_verify,python_verify,moonlab_wasm_replay}.json` |
| 2026-12-02 | `v1.0.0` | GitHub Actions CI Run `47027821138` (7/7 jobs GREEN) & Pages deploy Run `47027821125` (8/8 URLs HTTP 200) + Software Heritage Save Code Now (`id: 2719963`) | PASS | GitHub Release `v1.0.0` |
| 2026-12-02 | `v1.0.0` | Registered in `0thernes-research-archive` as `0TH-2026-031` (`e564ee6`, 61/61 archive pytest + DigiCert RFC 3161 `.tsr`) | PASS | `0thernes-research-archive` `0TH-2026-031` |
| 2026-12-03 | `v1.1.0` | Upgraded white paper to 14-page AMS-LaTeX manuscript (`0` warnings, `0.00 pt` overfull), clean-room arXiv compile (`0` warnings), live 14/14 Crossref/arXiv/retraction citation audit | PASS | `dist/Donahue_2026_pauli_doily_bridge.pdf`, `results/citations_verified.json` |
| 2026-12-03 | `v1.1.0` | Added `reference/naive_oracle.py`, 6/6 surgical Python mutation suite (`scripts/mutate.py`), C11 libFuzzer harness, DigiCert RFC 3161 `.tsr` + 3-calendar Bitcoin `.ots` timestamping on `data/MANIFEST.sha256`, 6-kernel Lean 4.35.0 Palomar CI, and Build Standard v1.2.0 100.0% audit | PASS | `data/MANIFEST.sha256.{tsr,ots}`, `docs/reviews/10-pass-adversarial-review.md` |
