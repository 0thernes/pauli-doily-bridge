# Limitations & Scope Boundaries (`LIMITATIONS.md`)

1. **Classical CPU Execution Only:** All Moonlab WebAssembly (`third_party/moonlab/moonlab.wasm`) and
   Python/NumPy dense-projector replays execute on classical CPU hardware. The vendored Moonlab WASM
   binary (`tsotchke/moonlab` commit `cd3b2347e3739327548708073d7e4ac710cc6a6c`) is pinned by SHA-256;
   this repository does not rebuild the upstream Emscripten toolchain from C source.
2. **WASM32 Struct-Layout Coupling (Hardened in `v2.0.0` via Pre-Flight Runtime Canary):** Direct
   amplitude readout (`HEAPU32[(ptr+8)>>2] >> 3`) matches `src/quantum/state.h` at pinned commit
   `cd3b2347e3739327548708073d7e4ac710cc6a6c`. As of `v2.0.0`, every Node replay script
   (`scripts/moonlab_abi_canary.mjs`) and every browser WASM lab (`site/{splits-and-replay,saniga-geometries,frontier-doilies,ovoid-splits}.html`)
   executes a 6-probe runtime ABI canary (`|0⟩, |1⟩, |+⟩, |i+⟩, X0|00⟩, X1|00⟩`, max err `< 1e-14`,
   plus wrong-offset `+12` rejection) before running any measurement, so any upstream ABI layout change
   fails immediately and loudly rather than returning silent garbage.
3. **Single-Solid Restriction (ELIMINATED in `v2.0.0` via `QCB-007`) & Higher-`N` Censuses:**
   In `v1.2.0`, `QCB-002` and `QCB-005` certified only the explicit eight-qubit solid
   `⟨ZZZIXZIX, IXIXXIXZ, IXYIXYIZ, XZXZYIIY⟩ ⊂ Q⁺(15,2)`. In `v2.0.0`, `QCB-007`
   (`UniversalRealSolids.lean`, `t7a`–`t7b`) proves universal real-solid factorization (`Ω_L = Ω_R`,
   `q_L = q_R`, `s_L s_R = s_full`) and the **All-`n` Zero-Cone Theorem** for **every** real solid
   of **every** qubit width `n : Nat` and **every** bipartition mask. Exhaustive census enumeration
   of all `N ≥ 5` quadratic doily multiplicities (beyond our explicit `N = 5` `n⁻ = 10` and
   anti-doily `n⁻ = 12` witnesses) remains future work.
4. **Measurement-Grouping Variance Boundary:** As honestly reported in Table 6 and Lab 5, spread-optimal
   basis compression minimizes *circuit count* (`15× / 7× / 3×` on `Q⁺(7,2) / W(5,2) / W(3,2)`, `2` bases on
   `H₂` and 4-spin Heisenberg), NOT automatically Neyman optimal shot variance: on the `SU(2)`-symmetric
   4-spin antiferromagnetic Heisenberg singlet (`E₀ = -8`), 3-circuit local QWC achieves strictly lower
   Neyman variance (`32.0 < 48.0`) with `0` CNOTs vs. `4` CNOTs for 2-circuit Bell-bond cliques due to
   negative bond-to-bond covariance within QWC groups.
5. **Ovoid `Cl₉` Entanglement Witness Boundary (`2+2` vs. `1|3`, Added in `v2.1.0`):** In `QCB-008`,
   `OvoidSplitsAG23.lean` (`T8d`) kernel-proves the universal symbolic `Cl₉` anticommutation cross-term
   cancellation ($H_O^2 = 9I_{16}$) and rational-square witness gap (`8 < 9`), while the global `2+2`
   separable ceiling `2√2 ≈ 2.828427` over all Type `G` splits is verified numerically (across all 13
   $B_4$-orbits and all 512 sign vectors on `O₄`). Furthermore, `H_O` witnesses simultaneous all-3
   `2+2` bipartition entanglement ONLY — NOT `1|3` genuine multipartite entanglement, because the
   exact analytical `1|3` biseparable product state at $\vec{n}_{q_0} = (-\sqrt{3/7}, 1/\sqrt{7}, \sqrt{3/7})$
   attains `<H_{O₄}> = 3.000000` (and `T2`/`T3` splits attain `3.0` even on `2+2` separable states).
6. **Nonad `d(E') = 252` SDP Closure & Open `[1,260, 1,358]` Bracket (Added in `v2.2.0`):** In `QCB-009`,
   `NonadS10Decad.lean` (`T9a`–`T9d`) kernel-proves the entire `S₁₀` Decad bijection, `24`-uniform
   `120`-quadric cover, `420`-grid lower bound `v(E'_{1,2}) ≥ 53`, `10`-section super-pigeonhole
   (`v(E') ≤ 251 → ∃ P, v(S_P) ≤ 89`), exact `4,096`-state `E_M` bounds `[27, 99]`, witness `252 / 1,358`,
   and the algebraic `GL(4,2) ⋊ C₂` proof of the universal `css_sign` `1,365` barrier across all `130,560`
   nonads strictly within `[propext, Quot.sound]`. The remaining `19`-orbit `W(5,2)` `n ≤ 89` census and
   zero-float exact-integer SDP verifier step closing `d(E') = 252` and lifting `d(ℒ_{9Q}) ≥ 1,260`
   lives in the companion repository `0thernes/pauli-contextuality-lab` (`v3.9.0`); the exact integer
   `d(ℒ_{9Q})` inside `[1,260, 1,358]` remains genuinely open.
7. **Exact Quasi-Quadric Parity-Circuit Closures (`QCB-010`, Added in `v2.3.0`):** `QuasiQuadricExact.lean`
   (`T10a`–`T10d`, strictly within `[propext, Quot.sound]`, zero `Classical.choice`) proves universal
   carry-free base-$2^{20}$ $\mathbb{F}_2$ negative-parity-circuit packing soundness and retires all four
   four-qubit quasi-quadric brackets to exact machine-checked equalities (`d(K_95) = 55`, `d(K_103) = 107`,
   `d(S_B^(4)) = 123`, `d(S_B^+) = 127`, four-way bit-exact FNV-1a digest `6dd2e4a1bc9d39bd`). The LP
   packing weights themselves are discovered externally by exact rational simplex and certified inside Lean.
8. **Finite-Size Spin Models & External Processed Data:** The QGT spectroscopy bridge covers finite
   2-spin and 4-spin Heisenberg models; the copper nitrate `nQFI = 2.299 ± 0.491` replay uses the
   SHA-256-pinned processed neutron structure factor published by Scheie et al. (arXiv:2409.15249), not
   raw detector time-of-flight event files.
9. **No External Peer Review:** This manuscript (`v2.3.0`) and repository are open-source independent
   research artifacts produced with disclosed AI assistance and have not undergone journal peer review.
