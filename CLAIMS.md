# Verification Claims & Epistemic Boundaries (`CLAIMS.md`)

Every claim in this repository and accompanying white paper is tagged by its exact verification tier.

| Claim ID | Claim Summary | Verification Tier | Machine-Checked Source |
|---|---|---|---|
| **C1 (`QCB-001`)** | Exact $2\times 2$ Gaussian-integer Pauli multiplication, involution, clash-commutation, and arbitrary-width $n$-qubit commutation/real-phase/triple-sign symmetry | **Lean 4.35.0 Kernel** (`[propext, Quot.sound]`) | `lean/PauliDoilyBridge/PauliAlgebra.lean` (`T1a`–`T1f`) |
| **C2 (`QCB-004`)** | Two-qubit doily `W(3,2) ≅ GQ(2,2)` has 15 lines, 3 negative lines, Peres–Mermin `d = 1`, doily `d = 3` via pure-kernel 10-grid 4-uniform cover, and exact `16 × 40 = 640` optimal sheets out of `32,768` | **Lean 4.35.0 Kernel** (`[propext, Quot.sound]`) + Rust + C11 + Python | `lean/PauliDoilyBridge/DoilyContextuality.lean` (`T2a`–`T2d`) |
| **C3 (`QCB-002`)** | Eight-qubit totally isotropic real `PG(3,2)` solid on `Q⁺(15,2)`: all 35 balanced `4+4` cuts satisfy `Ω_L = Ω_R`, rank histogram `{0:1, 2:18, 4:16}`, 8-edge parity law, and all 32 projected 4Q halves are linear `GQ(2,2)` doilies with `d = 3`, `640` optima, and negative-line counts `{3:3, 5:16, 7:13}` | **Lean 4.35.0 Kernel** (`[propext]`) + Rust + C11 + Python | `lean/PauliDoilyBridge/EightQubitSplits.lean` (`T3a`–`T3e`) |
| **C4 (`QCB-003`)** | Exact DIMACS 4-clause CNF equivalence, 8-outcome Born joint probability wrong-parity-zero & normalization, discrete spectral Cauchy–Schwarz `M_{-1}^2 ≤ M_0 g`, and audited CHSH angle/SE bounds | **Lean 4.35.0 Kernel** (`[propext, Quot.sound]`) | `lean/PauliDoilyBridge/BridgeContracts.lean` (`T4a`–`T4d`) |
| **C5 (WASM Parity)** | Live Clifford diagonalization of all 33 certified doilies (495 signed contexts × 8 states = 3,960 circuits = 31,680 probabilities) in pinned `tsotchke/moonlab` WASM 1.2.1 agrees with Python/NumPy dense projectors within `1.11e-15` with exact `0` wrong-parity mass | **Executable Cross-Check** (Node + Python/NumPy + Rust + C11, digest `2d6e76ef4b00f0e0`) | `scripts/replay_moonlab_wasm.mjs`, `results/moonlab_wasm_replay.json` |
| **C6 (Grouping & QGT)** | Heisenberg XXZ/H2 Bell-context grouping (36 configs, `< 2.22e-15`) and QGT spin spectroscopy (28 configs, native QGTL C diff `3.02e-10`; Cu(NO3)2·2.5D2O `nQFI = 2.299 ± 0.491`) | **Executable Cross-Check** + Pinned Published Data | `results/moonlab_pilot_receipt.json`, `results/spectroscopy_receipt.json` |

## What Is Explicitly NOT Claimed
- No external peer review has been performed on this preprint or software artifact.
- No physical quantum computer, hardware entropy source, or quantum computational advantage is claimed.
- No claim is made about unexercised features or downstream forks of `tsotchke/moonlab` or other third-party repositories.
