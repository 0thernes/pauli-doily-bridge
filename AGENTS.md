# AGENTS.md — Canonical Operating Instructions for `pauli-doily-bridge`

> **Single Source of Truth:** `AGENTS.md` is the canonical instruction file for all AI coding and verification agents working on `pauli-doily-bridge` (`CLAUDE.md`, `GEMINI.md`, and `.cursor/rules/build-standard.mdc` delegate here).

## Project Identity & Mission
- **Repository:** `https://github.com/0thernes/pauli-doily-bridge`
- **Live Observatory:** `https://0thernes.github.io/pauli-doily-bridge/`
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA, `0_0@0thernes.art`) — never write institutional or LLC claims.
- **Licenses:** Dual-licensed — Apache-2.0 (`LICENSE`) for code, CC-BY-4.0 (`LICENSE-DOCS`) for white paper & documentation, upstream MIT (`THIRD_PARTY_NOTICES.md`) for vendored `third_party/moonlab/`.
- **Core Purpose:** Machine-checked zero-Mathlib Lean 4.35.0 formalization (`QCB-001`–`QCB-004`, 31 audited declarations strictly within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`) and five-engine bit-identical cross-verification (canonical FNV-1a digest `2d6e76ef4b00f0e0`) of Pauli-doily contextuality (`W(3,2) ≅ GQ(2,2)`), all 35 balanced `4+4` cuts of the eight-qubit totally isotropic real `PG(3,2)` solid on `Q⁺(15,2)`, and live Tsotchke Moonlab WebAssembly 1.2.1 Clifford-diagonalized replay (`3,960` circuits, `31,680` Born probabilities).

## Architecture Map
- `lean/` — Zero-Mathlib Lean 4.35.0 library (`PauliAlgebra`, `DoilyContextuality`, `EightQubitSplits`, `BridgeContracts`, `NonVacuity`, `AdversarialTests`), immutable `Challenge.lean` / `PalomarChallenge.lean`, `Solution.lean` / `PalomarSolution.lean`, `VerifyAxioms.lean`, `comparator.json`, `STATEMENT_FIDELITY.md`.
- `rust/` — Zero-dependency Safe Rust verifier (`#![forbid(unsafe_code)]`, `clippy -D warnings`).
- `c/` — Strict ISO C11 verifier (`-Werror -Wpedantic -Wconversion -Wshadow`), ASan/UBSan + 100k fuzz (`fuzz_doily.c`) + libFuzzer harness (`libfuzzer_doily.c`).
- `src/pauli_doily_bridge/` — Python/NumPy exact dense $2^n\times 2^n$ projector oracle and cut census engine.
- `reference/naive_oracle.py` — Independent unoptimized brute-force reference oracle (zero shared imports from `pauli_doily_bridge`).
- `scripts/` — Fixture generator, Moonlab WASM replay (`replay_moonlab_wasm.mjs`), 6-mutant suite (`mutate.py`), figure generator (`make_figures.py`), blueprint builder (`build_blueprint.py`), citation verifier (`check_citations.py`), axiom drift guard (`check_readme_axioms.py`), manifest & RFC 3161/OTS stamper (`make_manifest.py`, `stamp_timestamps.py`), and Build Standard audit scripts (`Audit-Repo.ps1`, `audit-repo.sh`).
- `paper/` → `dist/` — 14-page AMS-LaTeX manuscript (`main.tex`, `references.bib`, vector `figures/fig1..4.pdf`), frozen PDF `dist/Donahue_2026_pauli_doily_bridge.pdf`, deterministic `dist/arxiv_submission.tar.gz`.
- `site/` — Zero-CDN GitHub Pages interactive observatory (`index.html`, `doily-bridge.html`, `splits-and-replay.html`, `tsotchke-bridge.html`, `blueprint/`).
- `docs/` — Architecture, ADRs, configuration, operations, FAQ, glossary, threat model, run log, verification guide, and 10-pass adversarial review.

## Hard Rules (Non-Negotiable)
1. **Commit & push directly to `main`** (never create PR templates, branch protection, git hooks, commit signing, Dependabot/Renovate, CodeRabbit, Copilot instructions, or `FUNDING.yml`).
2. **Never weaken formal proof standards:** Zero `sorry`, zero `admit`, zero `Classical.choice`, zero `bv_decide`/`native_decide`, zero custom `axiom` declarations, zero Mathlib. Every theorem in `lean/Challenge.lean` must remain untouched while proving.
3. **Zero fabrication:** Never invent numbers, citations, DOIs, or badges. Keep `README.md` verbatim `#print axioms` output synchronized with `results/lean_axioms.txt` (enforced by `scripts/check_readme_axioms.py`).
4. **Honest verification boundaries:** Always state that this preprint is **not externally peer reviewed**, disclose AI assistance accurately, and clarify that Moonlab/QGTL runs execute on classical CPU hardware.
5. **Privacy & hygiene:** Never commit secrets, personal emails/private correspondence, machine-specific absolute filesystem paths, or binaries > 5 MB. Enforce UTF-8 with LF endings (`.gitattributes`).

## Essential Verification Commands
```bash
just test          # Quickstart, naive oracle, pytest + Hypothesis, README axiom guard, BibTeX audit
just lean          # Lean 4.35.0 build, axiom diff, leanchecker & leanchecker-paranoid
just lean-6kernel  # Full 6-kernel Palomar check (Linux + bubblewrap)
just rust          # Clippy (-D warnings) + release tests + canonical digest
just c11           # Strict ISO C11 + ASan/UBSan + 100k fuzz + canonical digest
just wasm          # Live pinned Moonlab WASM 1.2.1 3,960-circuit replay
just mutate        # 6 isolated Python source mutants (must kill 6/6 = 100%)
just paper         # Figures + 0-warning Tectonic PDF + clean-room arXiv tarball
just timestamps    # SHA-256 manifests + DigiCert RFC 3161 (.tsr) + Bitcoin OTS (.ots) + 1-byte tamper test
just audit         # Ruff, mypy, and Build Standard v1.2.0 audit (must score 100.0%)
```
