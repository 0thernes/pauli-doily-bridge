# Tsotchke Classical-Quantum Ecosystem Map (`TSOTCHKE-REPO-MAP.md`)

Machine-readable snapshot (`fixtures/tsotchke-30-repo-portfolio.json`) inventories **30 distinct public GitHub repositories**
associated with the Tsotchke ecosystem (`17` personal under `tsotchke/`, `10` organizational under `Tsotchke-Corporation/`,
and `3` public collaborations). This bridge directly exercises and verifies three core scientific entry points:

1. **`tsotchke/moonlab`** (pinned commit `cd3b2347e3739327548708073d7e4ac710cc6a6c`, v1.2.1, MIT):
   - Vendored unmodified WebAssembly binary (`third_party/moonlab/moonlab.wasm`, SHA-256 verified)
   - Replayed live across all **33 certified doilies (495 signed contexts × 8 states = 3,960 Clifford circuits = 31,680 joint Born probabilities)** in `scripts/replay_moonlab_wasm.mjs` and live in the browser (`site/splits-and-replay.html`)
   - Replayed across **36 XXZ / H2 measurement-grouping configurations** (`results/moonlab_pilot_receipt.json`)
2. **`tsotchke/quantum_geometric_tensor`** (QGTL C kernel, SHA-256 `0e626617…a3e9ef`):
   - Cross-verified against exact spectral diagonalization across 28 staggered-field Heisenberg 2-spin and 4-spin configurations (`results/spectroscopy_receipt.json`, max diff `3.02e-10`, phase-gauge invariance `1.06e-14`), linked to Lean theorem `T4c` (`M_{-1}^2 ≤ M_0 g`) and published `Cu(NO3)2·2.5D2O` neutron data (`nQFI = 2.299 ± 0.491`)
3. **`tsotchke/eshkol`** & **Bell-test / RNG repositories** (`quantum_rng`, `classical_rng`):
   - Exact algebraic audit of CHSH angle bounds and four-correlator variance sum proved in Lean theorem `T4d`.

Browse and filter all 30 repositories interactively at
<https://0thernes.github.io/pauli-doily-bridge/tsotchke-bridge.html>.
