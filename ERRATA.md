# Errata & Post-Release Corrections (`ERRATA.md`)

All substantive mathematical, software, or manuscript corrections after each tagged release are logged here permanently for transparency.

| Date | Release | Severity | Location | Description & Resolution |
|---|---|---|---|---|
| 2026-12-03 | `v1.1.0` | Enhancement (non-defect) | `paper/main.tex`, `.github/workflows/ci.yml`, `repo.yaml` | Expanded manuscript from 8 to 14 pages with full formal proofs, Notation Table, Algorithms 5.2–5.3, Figure 4, Claims Ledger, and 14 live-verified references; upgraded CI to full 6-kernel Palomar verification (`lake check --paranoid` & `lake comparator --paranoid` under `bubblewrap`); added naive reference oracle, 6-mutant suite, DigiCert RFC 3161 + Bitcoin OTS timestamping, and 100.0% Build Standard v1.2.0 compliance. Zero errors discovered in `v1.0.0` formal proofs or canonical digest `2d6e76ef4b00f0e0`. |

*No mathematical errors or soundness defects have been reported to date.* Report discrepancies via GitHub Issues or `0_0@0thernes.art`.
