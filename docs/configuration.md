# Configuration & Pinned Environments (`docs/configuration.md`)

`pauli-doily-bridge` requires **no secrets, API keys, or cloud credentials** to build, prove, test, or run locally. Every external dependency is either pinned locally or verified offline.

## Pinned Toolchains
| Component | Pin File | Exact Version / Requirement |
|---|---|---|
| Lean 4 | `lean/lean-toolchain` | `leanprover/lean4:v4.35.0` |
| Safe Rust | `rust/Cargo.toml`, `rust/Cargo.lock` | Rust stable (`edition = "2021"`, 0 external crates) |
| ISO C11 | `c/Makefile` | `gcc` or `clang` with `-std=c11` + ASan/UBSan (optional `clang -fsanitize=fuzzer`) |
| Python | `pyproject.toml`, `requirements.lock.txt` | Python 3.11+ (`numpy==2.5.5`, `matplotlib==3.11.2`, `pytest==9.2.0`, `hypothesis==6.170.17`, `ruff==0.17.6`, `mypy==2.4.1`, `PyYAML==6.0.4`) |
| Node.js | `scripts/replay_moonlab_wasm.mjs` | Node.js 20+ (stdlib only, zero `npm` packages) |
| LaTeX | `paper/main.tex` | Tectonic `0.17.0` (or standard TeX Live with `amsart`, `microtype`, `tabularx`) |
| Moonlab WASM | `third_party/moonlab/` | Upstream `tsotchke/moonlab` `v1.2.1` commit `cd3b2347e3739327548708073d7e4ac710cc6a6c` (SHA-256 verified at runtime) |

## Environment Variables
- `PYTHONPATH=src:.` — Required when running `examples/quickstart_demo.py`, `tests/test_bridge.py`, or `scripts/mutate.py` without editable installation (`pip install -e .`).
- `CC` — Optional C11 compiler override for `c/Makefile` (defaults to `gcc`; set `CC=clang` for `make libfuzzer`).
- **No `.env` files are required or permitted in version control.**

## Line Endings & Encoding
- All tracked text files enforce **UTF-8 without BOM and LF (`\n`) endings** via `.gitattributes` and `.editorconfig`. This is critical because `scripts/replay_moonlab_wasm.mjs` checks the exact LF SHA-256 hash of `third_party/moonlab/moonlab.js` (`40d9ba95c0de395c43dbeaf4ee88e44f48abd4020d0cbe0bbd42aff9074e528a`).
