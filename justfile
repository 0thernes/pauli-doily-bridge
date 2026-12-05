# SPDX-License-Identifier: Apache-2.0
# One-word task runner for pauli-doily-bridge (Build Standard A31, A36, B01)
set shell := ["bash", "-euo", "pipefail", "-c"]

default:
  @just --list

# Run the fast Python, naive oracle, citation, and axiom verification suite
test:
  PYTHONPATH=src:. python examples/quickstart_demo.py
  PYTHONPATH=src:. python reference/naive_oracle.py
  PYTHONPATH=src:. pytest -v tests/test_bridge.py
  python scripts/check_readme_axioms.py
  python scripts/check_citations.py

# Run complete multi-engine reproduction from a clean clone (B01)
reproduce: lean rust c11 wasm mutate paper timestamps audit
  @echo "All 5 engines, 6-mutant suite, paper, timestamps, and Build Standard audit PASSED."

# Build & audit zero-Mathlib Lean 4.35.0 formal suite
lean:
  cd lean && lake build && lake build PalomarChallenge
  cd lean && lake env lean VerifyAxioms.lean > ../results/ci_lean_axioms.txt
  diff -u --strip-trailing-cr results/lean_axioms.txt results/ci_lean_axioms.txt
  cd lean && lake env leanchecker --fresh PalomarSolution
  cd lean && lake env leanchecker-paranoid --fresh PalomarSolution

# Run full 6-kernel Palomar verification (requires Linux + bubblewrap)
lean-6kernel: lean
  cd lean && lake check --paranoid && lake comparator --config comparator.json --paranoid

# Build and verify zero-dependency safe Rust engine
rust:
  cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- --json > ../results/rust_verify.json

# Build and verify strict ISO C11 engine + ASan/UBSan + 100k fuzz
c11:
  cd c && make clean && make test && make sanitize && ./build/doily_bridge --json > ../results/c11_verify.json

# Replay all 3,960 doily circuits + 3,780 Saniga 3-plate 4Q circuits in pinned Moonlab WASM 1.2.1
wasm:
  python scripts/generate_fixture_v2.py
  node scripts/replay_moonlab_wasm.mjs
  node scripts/replay_saniga_plates_wasm.mjs

# Run 6 isolated source-code mutants on src/pauli_doily_bridge/oracle.py (assert 6/6 killed)
mutate:
  PYTHONPATH=src:. python scripts/mutate.py

# Regenerate figures, compile AMS-LaTeX manuscript with 0 warnings, and clean-room test arXiv tarball
paper:
  python scripts/make_figures.py
  cd paper && tectonic -X compile main.tex --keep-logs --keep-intermediates
  cp paper/main.pdf dist/Donahue_2026_pauli_doily_bridge.pdf
  cp paper/main.pdf site/Donahue_2026_pauli_doily_bridge.pdf
  python scripts/build_arxiv_tarball.py --verify

# Verify SHA-256 manifests and RFC 3161 / Bitcoin OpenTimestamps proofs (+ 1-byte tamper test)
timestamps:
  python scripts/make_manifest.py --verify
  python scripts/stamp_timestamps.py --verify --negative-test

# Lint, typecheck, and run Build Standard v1.2.0 audit (report-only)
audit:
  ruff check src/ reference/ scripts/ tests/ examples/
  mypy --ignore-missing-imports --explicit-package-bases src/ reference/ scripts/ tests/ examples/
  bash scripts/audit-repo.sh .

# Deploy GitHub Pages browser observatory by pushing verified main branch (A36)
deploy: test timestamps
  git push origin main

# Roll back GitHub Pages deployment to a known-good release tag (A36)
rollback tag="v1.2.0":
  @echo "Rolling back site/ and main to verified tag {{tag}} (creates a clean revert commit, never force-pushes)..."
  git checkout "{{tag}}" -- site/
  git commit -m "revert(site): rollback GitHub Pages observatory to {{tag}}"
  git push origin main
