# Limitations & Scope Boundaries (`LIMITATIONS.md`)

1. **Classical CPU Execution Only:** All Moonlab WebAssembly (`third_party/moonlab/moonlab.wasm`) and
   Python/NumPy dense-projector replays execute on classical CPU hardware. The vendored Moonlab WASM
   binary (`tsotchke/moonlab` commit `cd3b2347e3739327548708073d7e4ac710cc6a6c`) is pinned by SHA-256;
   this repository does not rebuild the upstream Emscripten toolchain from C source.
2. **WASM32 Struct-Layout Coupling:** Direct amplitude readout (`HEAPU32[(ptr+8)>>2] >> 3`) matches
   `src/quantum/state.h` at pinned commit `cd3b2347e3739327548708073d7e4ac710cc6a6c` and must be
   re-verified if upgrading `third_party/moonlab/`.
3. **Specific Eight-Qubit Solid Instance:** Theorem `T3a`–`T3e` certifies the explicit real totally
   isotropic `PG(3,2)` solid `⟨ZZZIXZIX, IXIXXIXZ, IXYIXYIZ, XZXZYIIY⟩ ⊂ Q⁺(15,2)` across all 35 of
   its balanced `4+4` cuts. Classification of other non-isomorphic or complex solids in `W(15,2)` is
   outside the scope of this release.
4. **Finite-Size Spin Models & External Processed Data:** The QGT spectroscopy bridge covers finite
   2-spin and 4-spin Heisenberg models; the copper nitrate `nQFI = 2.299 ± 0.491` replay uses the
   SHA-256-pinned processed neutron structure factor published by Scheie et al. (arXiv:2409.15249), not
   raw detector time-of-flight event files.
5. **No External Peer Review:** This manuscript and repository are open-source independent research
   artifacts and have not undergone journal peer review.
