# Full Independent Replication Guide (`REPLICATION.md`)

All results, receipts, figures, browser observatory assets, and the white paper PDF can be
reproduced deterministically from source.

## Prerequisites
- **Lean 4:** `elan` with `leanprover/lean4:v4.35.0` (automatically selected by `lean/lean-toolchain`)
- **Rust:** `cargo` / `rustc` (stable; zero external crates required)
- **ISO C11:** `gcc` or `clang` with AddressSanitizer/UBSan support (`make` on Linux/macOS/WSL)
- **Python 3.12+:** `numpy`, `matplotlib`, `pytest`, `hypothesis`
- **Node.js 20+:** for live pinned Moonlab WebAssembly replay
- **Tectonic 0.15+ (or TeX Live):** for compiling `paper/main.tex`

## Step-by-Step Verification

### 1. Lean 4.35.0 Formal Suite & Multi-Kernel Audit
```bash
cd lean
lake build
lake build PalomarChallenge
lake env lean VerifyAxioms.lean | tee ../results/lean_axioms.txt
lake env leanchecker --fresh PalomarSolution
lake env leanchecker-paranoid --fresh PalomarSolution
cd ..
python scripts/check_readme_axioms.py
```
Expected: exit code `0` on every step; 31/31 audited declarations strictly within `[propext, Quot.sound]`.

### 2. Safe Rust Verifier
```bash
cd rust
cargo clippy --all-targets -- -D warnings
cargo test --release
cargo run --release -- --json > ../results/rust_verify.json
cd ..
```
Expected canonical digest: `2d6e76ef4b00f0e0`.

### 3. Strict ISO C11 Verifier, Sanitizers & 100k Fuzz
```bash
cd c
make clean && make test && make sanitize
./build/doily_bridge --json > ../results/c11_verify.json
cd ..
```
Expected canonical digest: `2d6e76ef4b00f0e0`; `100000` fuzz iterations, `0` failures.

### 4. Python Dense-Projector Oracle, Live Moonlab WASM Replay & Property Tests
```bash
python scripts/generate_fixture_v2.py
node scripts/replay_moonlab_wasm.mjs
pytest -v tests/test_bridge.py
```
Expected: `3,960` circuits (`31,680` joint probabilities), max diff vs dense projectors `1.11e-15`,
wrong-parity mass `0`, canonical digest `2d6e76ef4b00f0e0`, `7/7` tests passed.

### 5. Figures, Blueprint, White Paper PDF & SHA-256 Manifest
```bash
python scripts/make_figures.py
python scripts/build_blueprint.py
cd paper && tectonic -X compile main.tex --keep-logs && cd ..
python scripts/make_manifest.py --verify
```
Expected: zero warnings, zero overfull/underfull hboxes, SHA-256 manifest match across all artifacts.
