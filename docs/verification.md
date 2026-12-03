# Multi-Kernel & Multi-Engine Verification Guide (`docs/verification.md`)

## 1. Six-Kernel Lean 4.35.0 Proof Checking
Every formal target in `lean/comparator.json` (19 core theorems `T1a`–`T4d` plus the umbrella conjunction `prove_all_bridge_theorems`) is verified against the frozen signatures in `lean/PalomarChallenge.lean` by six independent Lean 4.35.0 kernels inside a Linux `bubblewrap` sandbox in CI:

1. **`lean`** (standard kernel during `lake build`)
2. **`leanchecker --fresh`** and **`leanchecker-paranoid --fresh`** (standalone external environment replay)
3. **`lean4lean`** (formally verified Lean typechecker written in Lean)
4. **`nanoda`** (independent Rust kernel)
5. **`con-leche`** (independent checker in Palomar Comparator)
6. **`con-ron`** (independent checker in Palomar Comparator)

### Axiom Discipline
`lean/VerifyAxioms.lean` prints `#print axioms` for all 31 declarations (20 Palomar targets + 4 `NonVacuity` witnesses + 7 `AdversarialTests`). Every declaration depends strictly on a subset of `[propext, Quot.sound]`:
- **0** uses of `Classical.choice`
- **0** uses of `sorryAx`
- **0** uses of `Lean.ofReduceBool` / `Lean.trustCompiler` (`bv_decide` / `native_decide`)
- **0** custom `axiom` declarations
- **0** Mathlib dependencies

### Live CI Tamper-Rejection Gate
Every CI run copies `lean/` to `/tmp/neg_lean_test` and runs **two independent sabotage tests**:
1. Replaces `prove_t1b` with `by sorry` → asserts `lake comparator --config comparator.json --paranoid` **fails**.
2. Injects `public axiom bogus_ci_axiom : T1bStmt` → asserts **both** `lake comparator --paranoid` fails **and** `VerifyAxioms.lean` diff against `results/lean_axioms.txt` detects `bogus_ci_axiom`.

## 2. Five-Engine Executable Cross-Verification
| Engine | Implementation Style | Key Check | Canonical Digest |
|---|---|---|---|
| **Safe Rust** (`rust/`) | Zero-dependency stdlib, `#![forbid(unsafe_code)]`, 3-OS matrix | Exhaustive `2^15` sheets across 33 doilies + mutations | `2d6e76ef4b00f0e0` |
| **ISO C11** (`c/`) | Strict `-Werror -Wpedantic -Wconversion -Wshadow` | Unit tests + ASan/UBSan + `100,000` fuzz + libFuzzer harness | `2d6e76ef4b00f0e0` |
| **Python + NumPy** (`src/`) | Exact dense `2^n x 2^n` Kronecker eigenprojectors | `31,680` Born probs, wrong-parity `0.0`, norm err `4.44e-16`, Hypothesis | `2d6e76ef4b00f0e0` |
| **Naive Reference Oracle** (`reference/`) | Unoptimized brute-force matrix/enumeration oracle, 0 shared imports | Independent parity check + strict `bool` rejection | `2d6e76ef4b00f0e0` |
| **Live Moonlab WASM 1.2.1** (`scripts/`) | Synthesized Clifford diagonalization (`31,888` gates) | `3,960` circuits vs NumPy (`max diff 1.11e-15`), sign-flip & wire-swap controls | `2d6e76ef4b00f0e0` |

## 3. Mutation Testing (`scripts/mutate.py`)
Six isolated surgical source-code mutants are applied one by one to temporary copies of `src/pauli_doily_bridge/oracle.py` (corrupting single-qubit phase exponents, clash predicates, triple-sign modulus, cut anchor logic, and doily parity): the test suite must kill **6/6 (100.0%)** mutants without modifying the working tree.
