# Full Independent Replication Guide (`REPLICATION.md`)

All results, formal proofs, fixtures, figures, browser observatory assets, cryptographic timestamps, and the 14-page white paper PDF can be reproduced deterministically from a clean clone.

## Prerequisites
- **Lean 4:** `elan` with `leanprover/lean4:v4.35.0` (automatically selected by `lean/lean-toolchain`; Linux + `bubblewrap` for all 6 independent kernels)
- **Rust:** `cargo` / `rustc` (stable; zero external crates required)
- **ISO C11:** `gcc` or `clang` with AddressSanitizer/UBSan support (`make` on Linux/macOS/WSL)
- **Python 3.11+:** pinned dependencies in `requirements.lock.txt` (`pip install -r requirements.lock.txt`)
- **Node.js 20+:** for live pinned Moonlab WebAssembly 1.2.1 replay (zero `npm` dependencies)
- **Tectonic 0.17.0 (or TeX Live):** for compiling `paper/main.tex`
- **OpenSSL:** for verifying DigiCert RFC 3161 `.tsr` timestamps

## One-Command Replication
```bash
just reproduce
```

## Step-by-Step Verification

### 1. Lean 4.35.0 Formal Suite & Six-Kernel Palomar Audit
```bash
cd lean
lake build
lake build PalomarChallenge
lake env lean VerifyAxioms.lean > ../results/ci_lean_axioms.txt
diff -u --strip-trailing-cr ../results/lean_axioms.txt ../results/ci_lean_axioms.txt
lake env leanchecker --fresh PalomarSolution
lake env leanchecker-paranoid --fresh PalomarSolution
# On Linux with bubblewrap (replays all 20 Palomar targets across all 6 kernels):
lake check --paranoid
lake comparator --config comparator.json --paranoid
cd ..
python scripts/check_readme_axioms.py
```
Expected: exit code `0` on every step; `31/31` audited declarations strictly within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.

### 2. Safe Rust Verifier
```bash
cd rust
cargo clippy --all-targets -- -D warnings
cargo test --release
cargo run --release -- --json > ../results/rust_verify.json
cd ..
```
Expected canonical digest: `2d6e76ef4b00f0e0`.

### 3. Strict ISO C11 Verifier, Sanitizers, 100k Fuzz & Optional libFuzzer
```bash
cd c
make clean && make test && make sanitize
./build/doily_bridge --json > ../results/c11_verify.json
# Optional (requires clang with libfuzzer runtime):
# make libfuzzer
cd ..
```
Expected canonical digest: `2d6e76ef4b00f0e0`; `100,000` fuzz iterations, `0` failures.

### 4. Python Oracle, Naive Reference Oracle, Mutation Suite & Live Moonlab WASM Replay
```bash
PYTHONPATH=src python examples/quickstart_demo.py
python reference/naive_oracle.py
python scripts/generate_fixture_v2.py
node scripts/replay_moonlab_wasm.mjs
PYTHONPATH=src:. pytest -v tests/test_bridge.py
PYTHONPATH=src:. python scripts/mutate.py
```
Expected: `3,960` circuits (`31,680` joint probabilities), max diff vs dense projectors `1.11e-15`, wrong-parity mass `0.0`, canonical digest `2d6e76ef4b00f0e0`, `6/6` (100.0%) mutants killed.

### 5. Figures, Blueprint, 14-Page White Paper PDF, Clean-Room arXiv & Timestamps
```bash
python scripts/make_figures.py
python scripts/build_blueprint.py
python scripts/check_citations.py
cd paper && tectonic -X compile main.tex --keep-logs --keep-intermediates && cd ..
python scripts/build_arxiv_tarball.py --verify
python scripts/make_manifest.py --verify
python scripts/stamp_timestamps.py --verify --negative-test
```
Expected: `0` warnings / `0` overfulls / `0` underfulls, `14/14` citations valid, SHA-256 manifests and DigiCert RFC 3161 + 3-calendar Bitcoin OTS proofs verified (with 1-byte negative tamper rejected).

---

## Replication Log

| Date (UTC) | Release | Environment / Runner | Engines Verified | Canonical Digest | Status |
|---|---|---|---|---|---|
| 2026-12-02 | `v1.0.0` | Windows 11 + WSL Ubuntu + GitHub Actions (`ubuntu`, `macos`, `windows`) | Lean 4.35.0 (`lean`, `leanchecker-paranoid`), Rust (3-OS), ISO C11 (ASan/UBSan + 100k fuzz), Python/NumPy + Hypothesis, Moonlab WASM 1.2.1 | `2d6e76ef4b00f0e0` | PASS (CI Run `47027821138`) |
| 2026-12-03 | `v1.1.0` | Windows 11 + WSL Ubuntu + GitHub Actions 6-Kernel Matrix (`ubuntu`, `macos`, `windows`) | Lean 4.35.0 (6 kernels + dual tamper gate), Rust (3-OS), ISO C11 (ASan/UBSan + 100k fuzz), Python/NumPy + Naive Oracle + 6/6 Mutants + Moonlab WASM 1.2.1 + DigiCert RFC 3161 + Bitcoin OTS | `2d6e76ef4b00f0e0` | PASS (100.0% Build Standard v1.2.0) |
