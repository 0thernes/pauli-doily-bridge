# Lean 4.35.0 Statement Fidelity Audit (`STATEMENT_FIDELITY.md`)

Maps every Palomar Comparator target (`lean/comparator.json`), NonVacuity witness, and
Adversarial refutation to the exact challenge ID (`QCB-001`–`QCB-008`) and white-paper theorem.

| Lean Declaration | Challenge / Paper Ref | Formal Mathematical Meaning | Audited Axioms |
|---|---|---|---|
| `PauliDoilyBridge.Palomar.prove_t1a` | `QCB-001` / Thm 2.1(a) | $M(p)M(q) = i^{\phi(p,q)}M(p\oplus q)$ over $\mathbb{Z}[i]^{2\times 2}$ | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t1b` | `QCB-001` / Thm 2.1(a) | $M(p)^2 = \mathrm{I}_2$ for all $p\in\mathcal{P}_1$ | *(none)* |
| `PauliDoilyBridge.Palomar.prove_t1c` | `QCB-001` / Thm 2.1(a) | $M(p)M(q)=M(q)M(p) \iff \mathrm{clash}(p,q)=0$ | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t1d` | `QCB-001` / Thm 2.1(b) | $\mathrm{commuteWord}(u,v)=\mathrm{commuteWord}(v,u)$ for arbitrary $n$-qubit words | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t1e` | `QCB-001` / Thm 2.1(b) | Commuting $n$-qubit words satisfy $\mathrm{phaseSum}(u,v)\equiv 0\pmod 2$ (real sign $\pm 1$) | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t1f` | `QCB-001` / Thm 2.1(b) | $\mathrm{tripleNeg}(u,v)=\mathrm{tripleNeg}(v,u)$ for commuting $n$-qubit words | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t2a` | `QCB-004` / Thm 2.2(a) | Canonical 2Q doily satisfies $\mathrm{GQ}(2,2)$ axioms, 15 lines, 3 negative lines | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t2b` | `QCB-004` / Thm 2.2(b) | Peres–Mermin $3\times 3$ grid misses $\ge 1$ context; `all_plus` attains $1$ | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t2c` | `QCB-004` / Thm 2.2(c) | Every $f:\mathbb{N}\to\mathrm{Bool}$ misses $\ge 3$ doily lines (pure-kernel 10-grid cover) | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t2d` | `QCB-004` / Thm 2.2(d) | `all_plus` attains $3$ misses; exact $16\times 40 = 640$ optimal sheets of $32{,}768$ | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t3a` | `QCB-002` / Sec. 3 | 15 distinct non-identity pairwise-commuting real words on $\mathcal{Q}^+(15,2)$ | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t3b` | `QCB-002` / Thm 3.1(a) | $\Omega_L = \Omega_R$ across all 35 balanced $4+4$ cuts | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t3c` | `QCB-002` / Thm 3.1(b) | Exact rank census $\{0:1,\;2:18,\;4:16\}$; `1278\|3456` rank 0; `1236\|4578`, `1678\|2345` rank 4 | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t3d` | `QCB-002` / Thm 3.1(c) | $\mathrm{rank}(\Omega_L)=4 \iff$ odd count of 8 rank-4 slot-pair edges inside $L$ | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t3e` | `QCB-002` / Thm 3.1(d–e) | All 32 projected 4Q halves: $\mathrm{GQ}(2,2)$, identical index triples, neg-line histogram $\{3:3,5:16,7:13\}$, 10-grid cover + 3-miss witness ($d=3$) | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t4a` | `QCB-003` / Thm 4.1(a) | 4-clause DIMACS CNF parity equivalence for signed triples | *(none)* |
| `PauliDoilyBridge.Palomar.prove_t4b` | `QCB-003` / Thm 4.1(b) | Exact 8-outcome Born joint probability: wrong-parity $=0$, sum $=1$ | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t4c` | `QCB-003` / Thm 4.1(c) | Exact discrete spectral Cauchy–Schwarz $(\sum w_k r_k)^2 \le (\sum w_k)(\sum w_k r_k^2)$ | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t4d` | `QCB-003` / Thm 4.1(d) | Formal CHSH angle bound ($p < 2q$) and 4-correlator variance sum $\le 4$ | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t5a` | `QCB-005` / Thm 5.1(a) | Pointwise $q_4(u_L)=q_4(u_R)$ across all 16 rank-4 cuts: 12 hyperbolic grids $\mathcal{Q}^+(3,2)$ (`1236\|4578`) vs. 4 elliptic ovoids $\mathcal{Q}^-(3,2)$ (`1678\|2345`, `1235\|4678`), 0 cones | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t5b` | `QCB-005` / Thm 5.1(b) | Plate 2 4Q Conwell heptad `YZIX..IYXX` spans $W(5,2)$ (63 pts, 315 lines: 118 neg, 197 pos), all 5 dotted-triangle products, and 35-pt/105-line Klein quadric $\mathcal{Q}^+(5,2)$ orthogonal to `{IXXZ, ZYXI, ZZIZ}` | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t5c` | `QCB-005` / Thm 5.1(c) | Plate 1 15-fold Singer-cycle PPIG `Z15`/`X15` commute at `[0,2,3,6,8,13,14]` and bijectively cover all 135 points of $\mathcal{Q}^+(7,2)$ | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t5d` | `QCB-005` / Thm 5.1(d) | Plate 3 octad poles sum to `YZYZ` (71 collinear pts), each induces 63-pt troily excluding `YZYZ`, and $\mathcal{Q}^+(7,2)$ lines partition by multiplicity into `{0:35, 1:840, 2:420, 3:280}` | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t6a` | `QCB-006` / Thm 7.1(a) | Exact 10-line $\mathbb{F}_2$ coboundary inverse on $\mathrm{GQ}(2,2)$: all 10 odd grids $\implies d=3$, $640$ optima, $3\le n^-\le 12$ | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t6b` | `QCB-006` / Thm 7.1(b) | All-$N$ linear doily rigidity ($d=3$, $640$ optima) and **All-$N$ Linear Parity Lock** ($n^-\equiv 1\pmod 2 \implies n^-\in\{3,5,7,9,11\}$) | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t6c` | `QCB-006` / Thm 7.1(c) | All-$N$ quadratic-twist coboundary law $\nu_Q=\nu_L\oplus\delta s_{q,p}$ plus explicit rupture witnesses ($N=3$: $4,6$; $N=4$: $11$; $N=5$: $10$ and anti-doily $12$) | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t6d` | `QCB-006` / Thm 7.1(d) | Exhaustive 3Q (`336` lin / `1,008` quad) & 4Q (`91,392` lin / `1,370,880` quad) doily censuses proving the exact 4Q `{10, 12}` lacunary gap | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t7a` | `QCB-007` / Thm 8.1(a) | All-$n$ universal real-solid factorization across arbitrary bipartition masks ($\Omega_L=\Omega_R$, $q_L=q_R$, $s_L s_R = s_{\mathrm{full}}$) | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t7b` | `QCB-007` / Thm 8.1(b) | **All-$n$ Zero-Cone Theorem**: every linear doily's real section is strictly $\mathcal{Q}^+(3,2)$ $(9,6)$ or $\mathcal{Q}^-(3,2)$ $(5,0)$ — zero cones ever | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_t7c` | `QCB-007` / Thm 8.1(c) | Constructive spread-optimal clique covers hitting $\lceil |S|/\alpha_{\max}\rceil$: $W(3,2)$ (`5`), Plate 2 $W(5,2)$ (`9`), Plate 1 $\mathcal{Q}^+(7,2)$ (`9`) | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t8a` | `QCB-008` / Thm 10.1 | Unique-symmetric-grid pole rigidity (`6+6>10` on all 9 asymmetric grids); all 72 `Q⁺(3,2)⊗Q⁺(3,2)` bijections embed into `AG(2,3)` with unique weight-4 double-neg intersection (`8` `YYYY`, `32` `#Y=2`, `32` `#Y=0`) | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t8b` | `QCB-008` / Thm 10.2 | Exact `O⁺(8,2)` count `960 = 13` pairwise-disjoint `B₄`-orbits; Identity-Free `AG(2,3)` Equivalence; Zero-Two Gap `[760,192,0,8]`; `3:27:9:1` taxonomy (`216,1944,648,72`, `T3 = Q⁻(3,2)×6-pt`); 8-class profile census | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t8c` | `QCB-008` / Thm 10.3 | All `8` triple-grid ovoids `O₀..O₇` (`O₄` = Metod PDF ovoid); 4-line `YYYY`-pencil (`4` shared lines, `1-1-1-1` split, `28` union); two complementary 4-ovoid spreads covering `33` pts with `0` commuting lines | `[propext]` |
| `PauliDoilyBridge.Palomar.prove_t8d` | `QCB-008` / Thm 10.4 | All `36` Peres–Mermin lines across Metod's 3 plates; universal symbolic `Cl₉` anticommutation cross-term cancellation (`H_O² = 9I`); exact rational-square gap `8 < 9` | `[propext, Quot.sound]` |
| `PauliDoilyBridge.Palomar.prove_all_bridge_theorems` | All / Palomar | Conjunction of `T1aStmt`–`T8dStmt` (35 Palomar Comparator targets) | `[propext, Quot.sound]` |
| `SanigaGeometries.encode4_bridge_sound` | `QCB-005` / Bridge | Exact equivalence between 8-bit symplectic `Nat` encoding and `PauliAlgebra` 4Q list operations | `[propext]` |
| `UniversalDoilies.sym4_preserves_comm_and_sign` | `QCB-006` / Bridge | Algebraic proof that $(C_3^4 \times \langle\tau_{XY}\rangle) \rtimes S_4$ preserves commutation and triple signs | `[propext, Quot.sound]` |
| `NonVacuity.nv1`–`nv7` | Non-vacuity | Constructive witnesses inhabiting every hypothesis bundle (incl. Plate 1/2/3, 5Q anti-doily, all-$n$ real solid, Metod `O₄` `AG(2,3)` & Orbit-0 `T3` elliptic-ovoid split) | $\subseteq$ `[propext]` |
| `AdversarialTests.adv1`–`adv12` | Sharpness / Negative controls | Refutes $d\ge 4$, PM $d\ge 2$, flipped sign, rank-0/2 cuts as doilies, wrong DIMACS parity, non-commuting PPIG offset `d=1`, even linear $n^-$, 4Q `{10,12}` doilies, degenerate `(7,3)` cones, double-grid ovoids (`0`), asymmetric grid splits, `T3` as `AG(2,3)`, and lines inside `S₃₃` | $\subseteq$ `[propext, Quot.sound]` |
