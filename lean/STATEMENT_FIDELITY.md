# Lean 4.35.0 Statement Fidelity Audit (`STATEMENT_FIDELITY.md`)

Maps every Palomar Comparator target (`lean/comparator.json`), NonVacuity witness, and
Adversarial refutation to the exact challenge ID (`QCB-001`–`QCB-004`) and white-paper theorem.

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
| `PauliDoilyBridge.Palomar.prove_all_bridge_theorems` | All / Palomar | Conjunction of `T1aStmt`–`T4dStmt` | `[propext, Quot.sound]` |
| `NonVacuity.nv1`–`nv4` | Non-vacuity | Constructive witnesses inhabiting every hypothesis bundle | $\subseteq$ `[propext]` |
| `AdversarialTests.adv1`–`adv7` | Sharpness / Negative controls | Refutes $d\ge 4$, PM $d\ge 2$, flipped sign, rank-0/rank-2 cuts as doilies, wrong DIMACS parity; proves Cauchy–Schwarz tightness | $\subseteq$ `[propext, Quot.sound]` |
