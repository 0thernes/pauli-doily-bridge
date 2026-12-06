module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.PauliAlgebra
public import PauliDoilyBridge.DoilyContextuality
public import PauliDoilyBridge.SanigaGeometries
public import PauliDoilyBridge.UniversalDoiliesData

/-!
# Universal All-`N` Linear & Quadratic Doilies and 4-Qubit Lacunary Gap (`UniversalDoilies`) — Challenge `QCB-006`

Zero-Mathlib, zero-`Classical.choice`, zero-`native_decide` pure-kernel proofs of:
- `t6a_gq22_cohomology_exactness`: Explicit 10-line `𝔽₂` coboundary inverse on `GQ(2,2)` proving that
  **every** 15-bit sign vector `ν` whose 10 Peres–Mermin grids all have odd parity satisfies
  `ν = stdSign ⊕ δ(pointSwitchOfSign ν)`, hence has exact contextuality degree `d = 3`, exact `640`
  optimal assignments (via explicit involution-bijection), and exact bounds `3 ≤ n⁻ ≤ 12`.
- `t6b_all_n_linear_doily_rigidity_and_parity_lock`: Structural induction over **all `N : Nat`**
  proving that **every** `N`-qubit linear doily `(g0, g1, g2, g3)` satisfies all 10 odd grid parities
  (hence `d = 3`, `640` optima) and the **All-`N` Linear Parity Lock**: `n⁻(𝒟) % 2 = 1`,
  so `n⁻(𝒟) ∈ {3, 5, 7, 9, 11}` for all `N ≥ 2`.
- `t6c_all_n_quadratic_twist_coboundary_and_rupture`: Structural induction over **all `N : Nat`**
  proving the exact quadratic-twist coboundary law `ν_{𝒟_{q,p}} = ν_𝒟 ⊕ δ(s_{q,p})`
  (so all `N`-qubit quadratic doilies preserve `d = 3`, `640` optima, and `3 ≤ n⁻ ≤ 12`), together
  with explicit witnesses rupturing the linear parity lock (`N = 3` quadratic `n⁻ = 4, 6`; `N = 4`
  linear `n⁻ = 11`; and `N = 5` quadratic `n⁻ = 10` and anti-doily `n⁻ = 12`).
- `t6d_three_and_four_qubit_exhaustive_census_and_lacunary_gap`: Exact exhaustive 3-qubit linear
  (`336`) and quadratic (`1,008`) doily censuses, algebraic proof of `(C_3^4 × ⟨τ_XY⟩) ⋊ S_4`
  sign invariance, 4-pole orbit decomposition (`12 + 54 + 108 + 81 = 255`), 58-orbit stabilizer
  partition covering all `336 × 3` hyperbolic lines, exact exhaustive 4-qubit linear doily census
  (`91,392`: `{3:22596, 5:33696, 7:32184, 9:2592, 11:324}`, matching Muller–Saniga–Giorgetti–de Boutray–Holweck 2022),
  and exact exhaustive 4-qubit quadratic doily census (`1,370,880`:
  `{3:210204, 4:313632, 5:255312, 6:183168, 7:240408, 8:132192, 9:34992, 10:0, 11:972, 12:0}`),
  proving the **4-qubit `{10, 12}` lacunary gap**.
-/

namespace PauliDoilyBridge.UniversalDoilies

open PauliAlgebra DoilyContextuality SanigaGeometries

/-! ### Part 1. `GQ(2,2)` Cohomology Exactness (`T6a`) -/

/-- Canonical 15 lines of `GQ(2,2)` indexed `0..14` matching `DoilyContextuality.doilyLines`. -/
@[expose] public def stdLineEndpoints (i : Nat) : Nat × Nat × Nat :=
  match i with
  | 0  => (1, 4, 5)
  | 1  => (1, 8, 9)
  | 2  => (1, 12, 13)
  | 3  => (2, 4, 6)
  | 4  => (2, 8, 10)
  | 5  => (2, 12, 14)
  | 6  => (3, 4, 7)
  | 7  => (3, 8, 11)
  | 8  => (3, 12, 15)
  | 9  => (5, 10, 15)
  | 10 => (5, 11, 14)
  | 11 => (6, 9, 15)
  | 12 => (6, 11, 13)
  | 13 => (7, 9, 14)
  | _  => (7, 10, 13)

/-- Standard 2-qubit `W(3,2)` line signs indexed `0..14` (`true` at lines `9, 12, 13`). -/
@[expose] public def stdSign (i : Nat) : Bool :=
  match i with
  | 9 | 12 | 13 => true
  | _ => false

/-- Coboundary `δ s` evaluated on line index `i ∈ 0..14`. -/
@[expose] public def coboundary (s : Nat → Bool) (i : Nat) : Bool :=
  let (a, b, c) := stdLineEndpoints i
  xor (xor (s a) (s b)) (s c)

/-- Parity of each of the 10 embedded Peres–Mermin grids `0..9` for sign vector `ν : Nat → Bool`. -/
@[expose] public def gridParity (ν : Nat → Bool) (k : Nat) : Bool :=
  match k with
  | 0 => xor (xor (xor (xor (xor (ν 0) (ν 4)) (ν 11)) (ν 1)) (ν 3)) (ν 9)
  | 1 => xor (xor (xor (xor (xor (ν 0) (ν 5)) (ν 12)) (ν 2)) (ν 3)) (ν 10)
  | 2 => xor (xor (xor (xor (xor (ν 1) (ν 8)) (ν 12)) (ν 2)) (ν 7)) (ν 11)
  | 3 => xor (xor (xor (xor (xor (ν 1) (ν 6)) (ν 10)) (ν 0)) (ν 7)) (ν 13)
  | 4 => xor (xor (xor (xor (xor (ν 2) (ν 6)) (ν 9))  (ν 0)) (ν 8)) (ν 14)
  | 5 => xor (xor (xor (xor (xor (ν 3) (ν 7)) (ν 14)) (ν 4)) (ν 6)) (ν 12)
  | 6 => xor (xor (xor (xor (xor (ν 3) (ν 8)) (ν 13)) (ν 5)) (ν 6)) (ν 11)
  | 7 => xor (xor (xor (xor (xor (ν 4) (ν 2)) (ν 13)) (ν 5)) (ν 1)) (ν 14)
  | 8 => xor (xor (xor (xor (xor (ν 5) (ν 7)) (ν 9))  (ν 4)) (ν 8)) (ν 10)
  | _ => xor (xor (xor (xor (xor (ν 9) (ν 13)) (ν 12)) (ν 10)) (ν 14)) (ν 11)

/-- All 10 Peres–Mermin grids have odd parity (`true`). -/
@[expose] public def all10GridsOdd (ν : Nat → Bool) : Bool :=
  gridParity ν 0 && gridParity ν 1 && gridParity ν 2 && gridParity ν 3 && gridParity ν 4 &&
  gridParity ν 5 && gridParity ν 6 && gridParity ν 7 && gridParity ν 8 && gridParity ν 9

/-- Explicit closed-form 10-line coboundary inverse `pointSwitchOfSign ν` (fixing points `1,2,3,4,8` to `false`). -/
@[expose] public def pointSwitchOfSign (ν : Nat → Bool) (m : Nat) : Bool :=
  let d0 := xor (ν 0) (stdSign 0)
  let d1 := xor (ν 1) (stdSign 1)
  let d2 := xor (ν 2) (stdSign 2)
  let d3 := xor (ν 3) (stdSign 3)
  let d4 := xor (ν 4) (stdSign 4)
  let d5 := xor (ν 5) (stdSign 5)
  let d6 := xor (ν 6) (stdSign 6)
  let d7 := xor (ν 7) (stdSign 7)
  let d8 := xor (ν 8) (stdSign 8)
  let d9 := xor (ν 9) (stdSign 9)
  let s15 := xor (xor d9 d0) d4
  let s12 := xor d8 s15
  match m with
  | 5  => d0
  | 6  => d3
  | 7  => d6
  | 9  => d1
  | 10 => d4
  | 11 => d7
  | 12 => s12
  | 13 => xor d2 s12
  | 14 => xor d5 s12
  | 15 => s15
  | _  => false

/-- Number of lines `0..14` violated by assignment `f` under arbitrary sign vector `ν`. -/
@[expose] public def missesOfSign (ν : Nat → Bool) (f : Nat → Bool) : Nat :=
  let m (i : Nat) := if (coboundary f i != ν i) then 1 else 0
  m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 +
  m 8 + m 9 + m 10 + m 11 + m 12 + m 13 + m 14

/-- Number of negative lines (`true`) in sign vector `ν` over `0..14`. -/
@[expose] public def negCountOfSign (ν : Nat → Bool) : Nat :=
  let b (i : Nat) := if ν i then 1 else 0
  b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 +
  b 8 + b 9 + b 10 + b 11 + b 12 + b 13 + b 14

private theorem bool_xor_assoc6_l11 (v0 v1 v3 v4 v9 v11 : Bool)
    (h : xor (xor (xor (xor (xor v0 v4) v11) v1) v3) v9 = true) :
    v11 = xor v3 (xor v1 (xor (xor (xor v9 true) v0) v4)) := by
  cases v0 <;> cases v1 <;> cases v3 <;> cases v4 <;> cases v9 <;> cases v11 <;> simp_all

private theorem bool_xor_assoc6_l14 (v0 v2 v4 v6 v8 v9 v14 : Bool)
    (h : xor (xor (xor (xor (xor v2 v6) v9) v0) v8) v14 = true) :
    v14 = xor (xor v6 v4) (xor v2 (xor v8 (xor (xor (xor v9 true) v0) v4))) := by
  cases v0 <;> cases v2 <;> cases v4 <;> cases v6 <;> cases v8 <;> cases v9 <;> cases v14 <;> simp_all

private theorem bool_xor_assoc6_l10 (v0 v4 v5 v7 v8 v9 v10 : Bool)
    (h : xor (xor (xor (xor (xor v5 v7) v9) v4) v8) v10 = true) :
    v10 = xor (xor v0 v7) (xor v5 (xor v8 (xor (xor (xor v9 true) v0) v4))) := by
  cases v0 <;> cases v4 <;> cases v5 <;> cases v7 <;> cases v8 <;> cases v9 <;> cases v10 <;> simp_all

private theorem bool_xor_assoc6_l12 (v3 v4 v6 v7 v12 v14 : Bool)
    (h : xor (xor (xor (xor (xor v3 v7) v14) v4) v6) v12 = true) :
    v12 = xor true (xor (xor v3 v7) (xor (xor v6 v4) v14)) := by
  cases v3 <;> cases v4 <;> cases v6 <;> cases v7 <;> cases v12 <;> cases v14 <;> simp_all

private theorem bool_xor_assoc6_l13 (v0 v1 v6 v7 v10 v13 : Bool)
    (h : xor (xor (xor (xor (xor v1 v6) v10) v0) v7) v13 = true) :
    v13 = xor true (xor (xor v6 v1) (xor (xor v0 v7) v10)) := by
  cases v0 <;> cases v1 <;> cases v6 <;> cases v7 <;> cases v10 <;> cases v13 <;> simp_all

private theorem xor_reassoc_check (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Exact coboundary decomposition: any sign vector with all 10 grids odd equals `stdSign ⊕ δ(pointSwitchOfSign ν)`. -/
public theorem coboundary_inverse_exact (ν : Nat → Bool) (hodd : all10GridsOdd ν = true) :
    ∀ i : Nat, i < 15 → ν i = xor (stdSign i) (coboundary (pointSwitchOfSign ν) i) := by
  have hg0 : gridParity ν 0 = true := by simp only [all10GridsOdd, Bool.and_eq_true] at hodd; exact hodd.1.1.1.1.1.1.1.1.1
  have hg3 : gridParity ν 3 = true := by simp only [all10GridsOdd, Bool.and_eq_true] at hodd; exact hodd.1.1.1.1.1.1.2
  have hg4 : gridParity ν 4 = true := by simp only [all10GridsOdd, Bool.and_eq_true] at hodd; exact hodd.1.1.1.1.1.2
  have hg5 : gridParity ν 5 = true := by simp only [all10GridsOdd, Bool.and_eq_true] at hodd; exact hodd.1.1.1.1.2
  have hg8 : gridParity ν 8 = true := by simp only [all10GridsOdd, Bool.and_eq_true] at hodd; exact hodd.1.2
  have hl11 : ν 11 = xor (ν 3) (xor (ν 1) (xor (xor (xor (ν 9) true) (ν 0)) (ν 4))) :=
    bool_xor_assoc6_l11 (ν 0) (ν 1) (ν 3) (ν 4) (ν 9) (ν 11) hg0
  have hl14 : ν 14 = xor (xor (ν 6) (ν 4)) (xor (ν 2) (xor (ν 8) (xor (xor (xor (ν 9) true) (ν 0)) (ν 4)))) :=
    bool_xor_assoc6_l14 (ν 0) (ν 2) (ν 4) (ν 6) (ν 8) (ν 9) (ν 14) hg4
  have hl10 : ν 10 = xor (xor (ν 0) (ν 7)) (xor (ν 5) (xor (ν 8) (xor (xor (xor (ν 9) true) (ν 0)) (ν 4)))) :=
    bool_xor_assoc6_l10 (ν 0) (ν 4) (ν 5) (ν 7) (ν 8) (ν 9) (ν 10) hg8
  have hl12_step : ν 12 = xor true (xor (xor (ν 3) (ν 7)) (xor (xor (ν 6) (ν 4)) (ν 14))) :=
    bool_xor_assoc6_l12 (ν 3) (ν 4) (ν 6) (ν 7) (ν 12) (ν 14) hg5
  have hl13_step : ν 13 = xor true (xor (xor (ν 6) (ν 1)) (xor (xor (ν 0) (ν 7)) (ν 10))) :=
    bool_xor_assoc6_l13 (ν 0) (ν 1) (ν 6) (ν 7) (ν 10) (ν 13) hg3
  intro i hi
  match i with
  | 0  => simp [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign]
  | 1  => simp [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign]
  | 2  => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.false_xor, Bool.xor_false]
          generalize (xor (ν 8) (xor (xor (xor (ν 9) true) (ν 0)) (ν 4))) = x
          cases ν 2 <;> cases x <;> rfl
  | 3  => simp [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign]
  | 4  => simp [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign]
  | 5  => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.false_xor, Bool.xor_false]
          generalize (xor (ν 8) (xor (xor (xor (ν 9) true) (ν 0)) (ν 4))) = x
          cases ν 5 <;> cases x <;> rfl
  | 6  => simp [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign]
  | 7  => simp [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign]
  | 8  => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.false_xor, Bool.xor_false]
          generalize (xor (xor (xor (ν 9) true) (ν 0)) (ν 4)) = x
          cases ν 8 <;> cases x <;> rfl
  | 9  => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.xor_false]
          cases ν 0 <;> cases ν 4 <;> cases ν 9 <;> rfl
  | 10 => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.false_xor, Bool.xor_false]
          exact hl10
  | 11 => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.false_xor, Bool.xor_false]
          rw [hl11]
          generalize (xor (xor (xor (ν 9) true) (ν 0)) (ν 4)) = x
          cases ν 3 <;> cases ν 1 <;> cases x <;> rfl
  | 12 => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.xor_false]
          rw [hl12_step, hl14]
          generalize (xor (ν 2) (xor (ν 8) (xor (xor (xor (ν 9) true) (ν 0)) (ν 4)))) = x
          generalize (xor (ν 6) (ν 4)) = y
          cases ν 3 <;> cases ν 7 <;> cases x <;> cases y <;> rfl
  | 13 => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.xor_false]
          rw [hl13_step, hl10]
          generalize (xor (ν 5) (xor (ν 8) (xor (xor (xor (ν 9) true) (ν 0)) (ν 4)))) = x
          generalize (xor (ν 0) (ν 7)) = y
          cases ν 1 <;> cases ν 6 <;> cases x <;> cases y <;> rfl
  | 14 => simp only [stdSign, coboundary, stdLineEndpoints, pointSwitchOfSign, Bool.false_xor, Bool.xor_false]
          exact hl14
  | i + 15 => omega

private theorem coboundary_xor (f s : Nat → Bool) (i : Nat) :
    coboundary (fun m => xor (f m) (s m)) i = xor (coboundary f i) (coboundary s i) := by
  simp only [coboundary]
  generalize stdLineEndpoints i = e
  rcases e with ⟨a, b, c⟩
  cases f a <;> cases f b <;> cases f c <;> cases s a <;> cases s b <;> cases s c <;> rfl

private theorem bne_xor_cancel (a b c : Bool) : (a != xor b c) = (xor a c != b) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Miss count under `stdSign` equals `DoilyContextuality.doilyMisses`. -/
public theorem missesOfSign_stdSign_eq (f : Nat → Bool) :
    missesOfSign stdSign f = doilyMisses f := by
  rw [doilyMisses_eq_sum f]
  rfl

/-- Coboundary shift invariance: if `ν = stdSign ⊕ δ s`, then `missesOfSign ν f = doilyMisses (f ⊕ s)`. -/
public theorem missesOfSign_eq_doilyMisses_shift (ν s f : Nat → Bool)
    (h : ∀ i < 15, ν i = xor (stdSign i) (coboundary s i)) :
    missesOfSign ν f = doilyMisses (fun m => xor (f m) (s m)) := by
  rw [← missesOfSign_stdSign_eq]
  have step : ∀ i < 15, (coboundary f i != ν i) = (coboundary (fun m => xor (f m) (s m)) i != stdSign i) := by
    intro i hi
    rw [h i hi, coboundary_xor, bne_xor_cancel]
  simp only [missesOfSign]
  rw [step 0 (by decide), step 1 (by decide), step 2 (by decide), step 3 (by decide),
      step 4 (by decide), step 5 (by decide), step 6 (by decide), step 7 (by decide),
      step 8 (by decide), step 9 (by decide), step 10 (by decide), step 11 (by decide),
      step 12 (by decide), step 13 (by decide), step 14 (by decide)]

private theorem add15_compl_eq_15
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Nat)
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 1) (h3 : a3 + b3 = 1)
    (h4 : a4 + b4 = 1) (h5 : a5 + b5 = 1) (h6 : a6 + b6 = 1) (h7 : a7 + b7 = 1)
    (h8 : a8 + b8 = 1) (h9 : a9 + b9 = 1) (h10 : a10 + b10 = 1) (h11 : a11 + b11 = 1)
    (h12 : a12 + b12 = 1) (h13 : a13 + b13 = 1) (h14 : a14 + b14 = 1) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14) +
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14) = 15 := by
  omega

/-- `negCountOfSign ν = missesOfSign ν (fun _ => false)` and `15 - negCountOfSign ν = missesOfSign ν (fun _ => true)`. -/
public theorem negCount_and_complement_eq_misses (ν : Nat → Bool) :
    negCountOfSign ν = missesOfSign ν (fun _ => false) ∧
    negCountOfSign ν + missesOfSign ν (fun _ => true) = 15 := by
  have h0 : ∀ b : Bool, (if b = true then 1 else 0) = (if ((false ^^ false ^^ false) != b) = true then 1 else 0) := by
    intro b; cases b <;> rfl
  have h1 : ∀ b : Bool, (if b = true then 1 else 0) + (if ((true ^^ true ^^ true) != b) = true then 1 else 0) = 1 := by
    intro b; cases b <;> rfl
  constructor
  · simp only [negCountOfSign, missesOfSign, coboundary]
    rw [h0 (ν 0), h0 (ν 1), h0 (ν 2), h0 (ν 3), h0 (ν 4), h0 (ν 5), h0 (ν 6), h0 (ν 7),
        h0 (ν 8), h0 (ν 9), h0 (ν 10), h0 (ν 11), h0 (ν 12), h0 (ν 13), h0 (ν 14)]
    rfl
  · simp only [negCountOfSign, missesOfSign, coboundary]
    exact add15_compl_eq_15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h1 (ν 0)) (h1 (ν 1)) (h1 (ν 2)) (h1 (ν 3)) (h1 (ν 4)) (h1 (ν 5)) (h1 (ν 6)) (h1 (ν 7))
      (h1 (ν 8)) (h1 (ν 9)) (h1 (ν 10)) (h1 (ν 11)) (h1 (ν 12)) (h1 (ν 13)) (h1 (ν 14))

/-- `QCB-006` (T6a): **`GQ(2,2)` Cohomology Exactness & Universal Rigidity.** -/
public theorem t6a_gq22_cohomology_exactness :
    ∀ ν : Nat → Bool, all10GridsOdd ν = true →
      let s := pointSwitchOfSign ν
      (∀ i < 15, ν i = xor (stdSign i) (coboundary s i)) ∧
      (∀ f : Nat → Bool, missesOfSign ν f = doilyMisses (fun m => xor (f m) (s m))) ∧
      (∀ f : Nat → Bool, missesOfSign ν f ≥ 3) ∧
      missesOfSign ν s = 3 ∧
      3 ≤ negCountOfSign ν ∧
      negCountOfSign ν ≤ 12 ∧
      (∀ f : Nat → Bool, (fun m => xor (xor (f m) (s m)) (s m)) = f) ∧
      16 * gaugeFixedOptCount = 640 := by
  intro ν hodd
  dsimp only
  have hinv := coboundary_inverse_exact ν hodd
  have hshift : ∀ f : Nat → Bool, missesOfSign ν f = doilyMisses (fun m => xor (f m) (pointSwitchOfSign ν m)) :=
    fun f => missesOfSign_eq_doilyMisses_shift ν (pointSwitchOfSign ν) f hinv
  have hnc := negCount_and_complement_eq_misses ν
  refine ⟨hinv, hshift, ?_, ?_, ?_, ?_, ?_, t2d_doily_witness_and_exact_640.2.2⟩
  · intro f
    rw [hshift f]
    exact t2c_doily_lower_bound_pure_kernel _
  · rw [hshift (pointSwitchOfSign ν)]
    have hzero : (fun m => xor (pointSwitchOfSign ν m) (pointSwitchOfSign ν m)) = (fun _ => false) := by
      funext m; cases pointSwitchOfSign ν m <;> rfl
    rw [hzero]
    exact t2d_doily_witness_and_exact_640.1
  · rw [hnc.1, hshift (fun _ => false)]
    exact t2c_doily_lower_bound_pure_kernel _
  · have hcomp : missesOfSign ν (fun _ => true) ≥ 3 := by
      rw [hshift (fun _ => true)]
      exact t2c_doily_lower_bound_pure_kernel _
    omega
  · intro f; funext m; cases f m <;> cases pointSwitchOfSign ν m <;> rfl

/-! ### Part 2. All-`N` Linear Doily Rigidity & Parity Lock (`T6b`) -/

/-- A 4-tuple of equal-length `N`-qubit Pauli words forming a standard `W(3,2)` symplectic basis:
    `(g0, g1)` and `(g2, g3)` anticommute; all 4 cross-pairs commute. -/
@[expose] public def SympBasis (g0 g1 g2 g3 : PauliWord) : Prop :=
  g0.length = g1.length ∧ g0.length = g2.length ∧ g0.length = g3.length ∧
  commuteWord g0 g1 = false ∧
  commuteWord g2 g3 = false ∧
  commuteWord g0 g2 = true ∧
  commuteWord g0 g3 = true ∧
  commuteWord g1 g2 = true ∧
  commuteWord g1 g3 = true

/-- Single-qubit linear combination for 4-bit mask `m ∈ 1..15`. -/
@[expose] public def word1OfMask (a0 a1 a2 a3 : Pauli1) (m : Nat) : Pauli1 :=
  let w0 := if (m &&& 1) != 0 then a0 else .I
  let w1 := if (m &&& 2) != 0 then Pauli1.xor w0 a1 else w0
  let w2 := if (m &&& 4) != 0 then Pauli1.xor w1 a2 else w1
  if (m &&& 8) != 0 then Pauli1.xor w2 a3 else w2

/-- Recursive multi-qubit linear combination for 4-bit mask `m ∈ 1..15` (all widths `N`). -/
@[expose] public def wordOfBasis (m : Nat) : PauliWord → PauliWord → PauliWord → PauliWord → PauliWord
  | a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3 =>
      word1OfMask a0 a1 a2 a3 m :: wordOfBasis m t0 t1 t2 t3
  | _, _, _, _ => []

/-- Sign of line `i ∈ 0..14` in the linear doily generated by `(g0, g1, g2, g3)`. -/
@[expose] public def linearDoilySign (g0 g1 g2 g3 : PauliWord) (i : Nat) : Bool :=
  let (a, b, _) := stdLineEndpoints i
  tripleNeg (wordOfBasis a g0 g1 g2 g3) (wordOfBasis b g0 g1 g2 g3)

private def linePhase (g0 g1 g2 g3 : PauliWord) (i : Nat) : Nat :=
  let (a, b, _) := stdLineEndpoints i
  phaseSum (wordOfBasis a g0 g1 g2 g3) (wordOfBasis b g0 g1 g2 g3)

private def lineClash (g0 g1 g2 g3 : PauliWord) (i : Nat) : Nat :=
  let (a, b, _) := stdLineEndpoints i
  clashCount (wordOfBasis a g0 g1 g2 g3) (wordOfBasis b g0 g1 g2 g3)

private def linePhase1 (a0 a1 a2 a3 : Pauli1) (i : Nat) : Nat :=
  let (a, b, _) := stdLineEndpoints i
  Pauli1.phase (word1OfMask a0 a1 a2 a3 a) (word1OfMask a0 a1 a2 a3 b)

private def lineClash1 (a0 a1 a2 a3 : Pauli1) (i : Nat) : Nat :=
  let (a, b, _) := stdLineEndpoints i
  Pauli1.clash (word1OfMask a0 a1 a2 a3 a) (word1OfMask a0 a1 a2 a3 b)

private def maskClash1 (mask : Nat) (a0 a1 a2 a3 : Pauli1) : Nat :=
  (if (mask &&& 1)  != 0 then Pauli1.clash a0 a1 else 0) +
  (if (mask &&& 2)  != 0 then Pauli1.clash a0 a2 else 0) +
  (if (mask &&& 4)  != 0 then Pauli1.clash a0 a3 else 0) +
  (if (mask &&& 8)  != 0 then Pauli1.clash a1 a2 else 0) +
  (if (mask &&& 16) != 0 then Pauli1.clash a1 a3 else 0) +
  (if (mask &&& 32) != 0 then Pauli1.clash a2 a3 else 0)

private def maskClashWord (mask : Nat) (g0 g1 g2 g3 : PauliWord) : Nat :=
  (if (mask &&& 1)  != 0 then clashCount g0 g1 else 0) +
  (if (mask &&& 2)  != 0 then clashCount g0 g2 else 0) +
  (if (mask &&& 4)  != 0 then clashCount g0 g3 else 0) +
  (if (mask &&& 8)  != 0 then clashCount g1 g2 else 0) +
  (if (mask &&& 16) != 0 then clashCount g1 g3 else 0) +
  (if (mask &&& 32) != 0 then clashCount g2 g3 else 0)

private def lineClashMask (i : Nat) : Nat :=
  match i with
  | 0  => 2
  | 1  => 4
  | 2  => 6
  | 3  => 8
  | 4  => 16
  | 5  => 24
  | 6  => 10
  | 7  => 20
  | 8  => 30
  | 9  => 45
  | 10 => 47
  | 11 => 51
  | 12 => 59
  | 13 => 55
  | _  => 61

/-- Zero-Mathlib universal quantifier bridge over `Pauli1`. -/
public theorem forall_pauli1 (P : Pauli1 → Bool) (h : Pauli1.all.all P = true) :
    ∀ x : Pauli1, P x = true := by
  intro x
  simp only [Pauli1.all, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases x
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Zero-Mathlib universal quantifier bridge over `0..n-1`. -/
public theorem forall_lt_of_range (n : Nat) (P : Nat → Bool)
    (h : (List.range n).all P = true) : ∀ k, k < n → P k = true := by
  intro k hk
  exact (List.all_eq_true.mp h) k (List.mem_range.mpr hk)

private theorem lineClash1_mod2 :
    ∀ (k : Fin 15) (a0 a1 a2 a3 : Pauli1),
      lineClash1 a0 a1 a2 a3 k.1 % 2 = maskClash1 (lineClashMask k.1) a0 a1 a2 a3 % 2 := by
  have hall : (List.range 15).all (fun k =>
      Pauli1.all.all fun a0 => Pauli1.all.all fun a1 => Pauli1.all.all fun a2 => Pauli1.all.all fun a3 =>
        lineClash1 a0 a1 a2 a3 k % 2 == maskClash1 (lineClashMask k) a0 a1 a2 a3 % 2) = true := by
    decide
  intro k a0 a1 a2 a3
  have h1 := forall_lt_of_range 15 _ hall k.1 k.2
  have h2 := forall_pauli1 _ h1 a0
  have h3 := forall_pauli1 _ h2 a1
  have h4 := forall_pauli1 _ h3 a2
  have h5 := forall_pauli1 _ h4 a3
  exact beq_iff_eq.mp h5

private theorem lineClash_mod2_ind (i : Nat) (hi : i < 15) :
    ∀ g0 g1 g2 g3 : PauliWord,
      g0.length = g1.length → g0.length = g2.length → g0.length = g3.length →
      lineClash g0 g1 g2 g3 i % 2 = maskClashWord (lineClashMask i) g0 g1 g2 g3 % 2
  | [], [], [], [], _, _, _ => by simp [lineClash, wordOfBasis, clashCount, maskClashWord]
  | a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3, h1, h2, h3 => by
      have ih := lineClash_mod2_ind i hi t0 t1 t2 t3
        (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)
      have hslot := lineClash1_mod2 ⟨i, hi⟩ a0 a1 a2 a3
      simp only [lineClash, wordOfBasis, clashCount, maskClashWord, lineClash1, maskClash1] at *
      generalize lineClashMask i = M at *
      cases b0 : ((M &&& 1) != 0) <;> cases b1 : ((M &&& 2) != 0) <;>
      cases b2 : ((M &&& 4) != 0) <;> cases b3 : ((M &&& 8) != 0) <;>
      cases b4 : ((M &&& 16) != 0) <;> cases b5 : ((M &&& 32) != 0) <;>
      simp only [b0, b1, b2, b3, b4, b5, Bool.false_eq_true, ↓reduceIte] at hslot ih ⊢ <;> omega
  | [], _ :: _, _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, h2, _ => by cases h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by cases h3

/-- Every one of the 15 lines of a symplectic basis `(g0, g1, g2, g3)` commutes (hence has even `phaseSum`). -/
private theorem sympBasis_line_phase_even {g0 g1 g2 g3 : PauliWord}
    (hb : SympBasis g0 g1 g2 g3) (i : Nat) (hi : i < 15) :
    linePhase g0 g1 g2 g3 i % 2 = 0 := by
  rcases hb with ⟨hl1, hl2, hl3, hc01, hc23, hc02, hc03, hc12, hc13⟩
  have ho01 : clashCount g0 g1 % 2 = 1 := by simp [commuteWord] at hc01; omega
  have ho23 : clashCount g2 g3 % 2 = 1 := by simp [commuteWord] at hc23; omega
  have he02 : clashCount g0 g2 % 2 = 0 := by simp [commuteWord] at hc02; exact hc02
  have he03 : clashCount g0 g3 % 2 = 0 := by simp [commuteWord] at hc03; exact hc03
  have he12 : clashCount g1 g2 % 2 = 0 := by simp [commuteWord] at hc12; exact hc12
  have he13 : clashCount g1 g3 % 2 = 0 := by simp [commuteWord] at hc13; exact hc13
  have hcl := lineClash_mod2_ind i hi g0 g1 g2 g3 hl1 hl2 hl3
  have hm0 : ∀ k : Fin 15, ((lineClashMask k.1 &&& 1) != 0) = ((lineClashMask k.1 &&& 32) != 0) := by decide
  have hm := hm0 ⟨i, hi⟩
  have hcw : maskClashWord (lineClashMask i) g0 g1 g2 g3 % 2 = 0 := by
    simp only [maskClashWord]
    rw [hm]
    cases b0 : ((lineClashMask i &&& 32) != 0) <;>
    cases b1 : ((lineClashMask i &&& 2) != 0) <;>
    cases b2 : ((lineClashMask i &&& 4) != 0) <;>
    cases b3 : ((lineClashMask i &&& 8) != 0) <;>
    cases b4 : ((lineClashMask i &&& 16) != 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hparity : linePhase g0 g1 g2 g3 i % 2 = lineClash g0 g1 g2 g3 i % 2 := by
    simp only [linePhase, lineClash]
    exact phaseSum_parity_eq_clashCount _ _
  omega

private def gridLineIdx (k : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match k with
  | 0 => (0, 4, 11, 1, 3, 9)
  | 1 => (0, 5, 12, 2, 3, 10)
  | 2 => (1, 8, 12, 2, 7, 11)
  | 3 => (1, 6, 10, 0, 7, 13)
  | 4 => (2, 6, 9,  0, 8, 14)
  | 5 => (3, 7, 14, 4, 6, 12)
  | 6 => (3, 8, 13, 5, 6, 11)
  | 7 => (4, 2, 13, 5, 1, 14)
  | 8 => (5, 7, 9,  4, 8, 10)
  | _ => (9, 13, 12, 10, 14, 11)

private def gridPhaseMask (k : Nat) : Nat :=
  match k with
  | 0 => 52 | 1 => 42 | 2 => 56 | 3 => 48 | 4 => 40
  | 5 => 36 | 6 => 34 | 7 => 62 | 8 => 38 | _ => 32

private def gridPhaseSum (k : Nat) (g0 g1 g2 g3 : PauliWord) : Nat :=
  let (i0, i1, i2, i3, i4, i5) := gridLineIdx k
  linePhase g0 g1 g2 g3 i0 + linePhase g0 g1 g2 g3 i1 + linePhase g0 g1 g2 g3 i2 +
  linePhase g0 g1 g2 g3 i3 + linePhase g0 g1 g2 g3 i4 + linePhase g0 g1 g2 g3 i5

private def gridPhaseSum1 (k : Nat) (a0 a1 a2 a3 : Pauli1) : Nat :=
  let (i0, i1, i2, i3, i4, i5) := gridLineIdx k
  linePhase1 a0 a1 a2 a3 i0 + linePhase1 a0 a1 a2 a3 i1 + linePhase1 a0 a1 a2 a3 i2 +
  linePhase1 a0 a1 a2 a3 i3 + linePhase1 a0 a1 a2 a3 i4 + linePhase1 a0 a1 a2 a3 i5

private def all15PhaseSum (g0 g1 g2 g3 : PauliWord) : Nat :=
  linePhase g0 g1 g2 g3 0 + linePhase g0 g1 g2 g3 1 + linePhase g0 g1 g2 g3 2 +
  linePhase g0 g1 g2 g3 3 + linePhase g0 g1 g2 g3 4 + linePhase g0 g1 g2 g3 5 +
  linePhase g0 g1 g2 g3 6 + linePhase g0 g1 g2 g3 7 + linePhase g0 g1 g2 g3 8 +
  linePhase g0 g1 g2 g3 9 + linePhase g0 g1 g2 g3 10 + linePhase g0 g1 g2 g3 11 +
  linePhase g0 g1 g2 g3 12 + linePhase g0 g1 g2 g3 13 + linePhase g0 g1 g2 g3 14

private def all15PhaseSum1 (a0 a1 a2 a3 : Pauli1) : Nat :=
  linePhase1 a0 a1 a2 a3 0 + linePhase1 a0 a1 a2 a3 1 + linePhase1 a0 a1 a2 a3 2 +
  linePhase1 a0 a1 a2 a3 3 + linePhase1 a0 a1 a2 a3 4 + linePhase1 a0 a1 a2 a3 5 +
  linePhase1 a0 a1 a2 a3 6 + linePhase1 a0 a1 a2 a3 7 + linePhase1 a0 a1 a2 a3 8 +
  linePhase1 a0 a1 a2 a3 9 + linePhase1 a0 a1 a2 a3 10 + linePhase1 a0 a1 a2 a3 11 +
  linePhase1 a0 a1 a2 a3 12 + linePhase1 a0 a1 a2 a3 13 + linePhase1 a0 a1 a2 a3 14

private theorem gridPhaseSum1_law :
    ∀ (k : Fin 10) (a0 a1 a2 a3 : Pauli1),
      gridPhaseSum1 k.1 a0 a1 a2 a3 % 4 = (2 * maskClash1 (gridPhaseMask k.1) a0 a1 a2 a3) % 4 := by
  have hall : (List.range 10).all (fun k =>
      Pauli1.all.all fun a0 => Pauli1.all.all fun a1 => Pauli1.all.all fun a2 => Pauli1.all.all fun a3 =>
        gridPhaseSum1 k a0 a1 a2 a3 % 4 == (2 * maskClash1 (gridPhaseMask k) a0 a1 a2 a3) % 4) = true := by
    decide
  intro k a0 a1 a2 a3
  exact beq_iff_eq.mp (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _
    (forall_lt_of_range 10 _ hall k.1 k.2) a0) a1) a2) a3)

private theorem all15PhaseSum1_law :
    ∀ a0 a1 a2 a3 : Pauli1,
      all15PhaseSum1 a0 a1 a2 a3 % 4 = (2 * Pauli1.clash a2 a3) % 4 := by
  have hall : (Pauli1.all.all fun a0 => Pauli1.all.all fun a1 => Pauli1.all.all fun a2 => Pauli1.all.all fun a3 =>
        all15PhaseSum1 a0 a1 a2 a3 % 4 == (2 * Pauli1.clash a2 a3) % 4) = true := by
    decide
  intro a0 a1 a2 a3
  exact beq_iff_eq.mp (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _ hall a0) a1) a2) a3)

private theorem linePhase_cons (i : Nat) (a0 a1 a2 a3 : Pauli1) (t0 t1 t2 t3 : PauliWord) :
    linePhase (a0 :: t0) (a1 :: t1) (a2 :: t2) (a3 :: t3) i =
      linePhase1 a0 a1 a2 a3 i + linePhase t0 t1 t2 t3 i := by
  simp only [linePhase, linePhase1, wordOfBasis, phaseSum]

private theorem gridPhaseSum_mod4_ind (k : Fin 10) :
    ∀ g0 g1 g2 g3 : PauliWord,
      g0.length = g1.length → g0.length = g2.length → g0.length = g3.length →
      gridPhaseSum k.1 g0 g1 g2 g3 % 4 = (2 * maskClashWord (gridPhaseMask k.1) g0 g1 g2 g3) % 4
  | [], [], [], [], _, _, _ => by
      match k with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ =>
        simp [gridPhaseSum, linePhase, wordOfBasis, phaseSum, maskClashWord, clashCount]
  | a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3, h1, h2, h3 => by
      have ih := gridPhaseSum_mod4_ind k t0 t1 t2 t3
        (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)
      have hslot := gridPhaseSum1_law k a0 a1 a2 a3
      have hsplit : gridPhaseSum k.1 (a0 :: t0) (a1 :: t1) (a2 :: t2) (a3 :: t3) =
          gridPhaseSum1 k.1 a0 a1 a2 a3 + gridPhaseSum k.1 t0 t1 t2 t3 := by
        simp only [gridPhaseSum, gridPhaseSum1]
        generalize gridLineIdx k.1 = idx
        rcases idx with ⟨i0, i1, i2, i3, i4, i5⟩
        simp only [linePhase_cons]; omega
      have hmsplit : maskClashWord (gridPhaseMask k.1) (a0 :: t0) (a1 :: t1) (a2 :: t2) (a3 :: t3) =
          maskClash1 (gridPhaseMask k.1) a0 a1 a2 a3 + maskClashWord (gridPhaseMask k.1) t0 t1 t2 t3 := by
        simp only [maskClashWord, maskClash1, clashCount]
        generalize gridPhaseMask k.1 = M
        cases b0 : ((M &&& 1) != 0) <;> cases b1 : ((M &&& 2) != 0) <;>
        cases b2 : ((M &&& 4) != 0) <;> cases b3 : ((M &&& 8) != 0) <;>
        cases b4 : ((M &&& 16) != 0) <;> cases b5 : ((M &&& 32) != 0) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [hsplit, hmsplit]; omega
  | [], _ :: _, _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, h2, _ => by cases h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by cases h3

private theorem all15PhaseSum_mod4_ind :
    ∀ g0 g1 g2 g3 : PauliWord,
      g0.length = g1.length → g0.length = g2.length → g0.length = g3.length →
      all15PhaseSum g0 g1 g2 g3 % 4 = (2 * clashCount g2 g3) % 4
  | [], [], [], [], _, _, _ => by
      simp [all15PhaseSum, linePhase, wordOfBasis, phaseSum, clashCount]
  | a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3, h1, h2, h3 => by
      have ih := all15PhaseSum_mod4_ind t0 t1 t2 t3
        (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)
      have hslot := all15PhaseSum1_law a0 a1 a2 a3
      have hsplit : all15PhaseSum (a0 :: t0) (a1 :: t1) (a2 :: t2) (a3 :: t3) =
          all15PhaseSum1 a0 a1 a2 a3 + all15PhaseSum t0 t1 t2 t3 := by
        simp only [all15PhaseSum, all15PhaseSum1, linePhase_cons]; omega
      simp only [hsplit, clashCount]; omega
  | [], _ :: _, _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, h2, _ => by cases h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by cases h3

private theorem even_phase_eq_two_neg (p : Nat) (he : p % 2 = 0) :
    p % 4 = 2 * (if (p % 4 == 2) then 1 else 0) := by
  by_cases h : p % 4 = 2
  · simp [h]
  · have : p % 4 = 0 := by omega
    simp [this]

private theorem xor6_true_of_sum_mod4 {p0 p1 p2 p3 p4 p5 : Nat}
    (e0 : p0 % 2 = 0) (e1 : p1 % 2 = 0) (e2 : p2 % 2 = 0)
    (e3 : p3 % 2 = 0) (e4 : p4 % 2 = 0) (e5 : p5 % 2 = 0)
    (hsum : (p0 + p1 + p2 + p3 + p4 + p5) % 4 = 2) :
    xor (xor (xor (xor (xor (p0 % 4 == 2) (p1 % 4 == 2)) (p2 % 4 == 2))
        (p3 % 4 == 2)) (p4 % 4 == 2)) (p5 % 4 == 2) = true := by
  have q0 := even_phase_eq_two_neg p0 e0
  have q1 := even_phase_eq_two_neg p1 e1
  have q2 := even_phase_eq_two_neg p2 e2
  have q3 := even_phase_eq_two_neg p3 e3
  have q4 := even_phase_eq_two_neg p4 e4
  have q5 := even_phase_eq_two_neg p5 e5
  cases b0 : (p0 % 4 == 2) <;> cases b1 : (p1 % 4 == 2) <;> cases b2 : (p2 % 4 == 2) <;>
  cases b3 : (p3 % 4 == 2) <;> cases b4 : (p4 % 4 == 2) <;> cases b5 : (p5 % 4 == 2) <;>
  simp only [b0, b1, b2, b3, b4, b5, Bool.false_eq_true, ↓reduceIte] at q0 q1 q2 q3 q4 q5 ⊢ <;>
  try rfl
  all_goals omega

/-- `QCB-006` (T6b): **All-`N` Universal Linear Doily Rigidity & Linear Parity Lock.** -/
public theorem t6b_all_n_linear_doily_rigidity_and_parity_lock :
    ∀ g0 g1 g2 g3 : PauliWord, SympBasis g0 g1 g2 g3 →
      let ν := linearDoilySign g0 g1 g2 g3
      all10GridsOdd ν = true ∧
      (∀ f : Nat → Bool, missesOfSign ν f ≥ 3) ∧
      (missesOfSign ν (pointSwitchOfSign ν) = 3) ∧
      negCountOfSign ν % 2 = 1 ∧
      3 ≤ negCountOfSign ν ∧
      negCountOfSign ν ≤ 12 := by
  intro g0 g1 g2 g3 hb
  dsimp only
  have hl1 := hb.1
  have hl2 := hb.2.1
  have hl3 := hb.2.2.1
  have hc23 : clashCount g2 g3 % 2 = 1 := by
    have h := hb.2.2.2.2.1
    simp [commuteWord] at h; omega
  have he02 : clashCount g0 g2 % 2 = 0 := by have h := hb.2.2.2.2.2.1; simp [commuteWord] at h; exact h
  have he03 : clashCount g0 g3 % 2 = 0 := by have h := hb.2.2.2.2.2.2.1; simp [commuteWord] at h; exact h
  have he12 : clashCount g1 g2 % 2 = 0 := by have h := hb.2.2.2.2.2.2.2.1; simp [commuteWord] at h; exact h
  have he13 : clashCount g1 g3 % 2 = 0 := by have h := hb.2.2.2.2.2.2.2.2; simp [commuteWord] at h; exact h
  have hgrid : ∀ k : Fin 10, gridParity (linearDoilySign g0 g1 g2 g3) k.1 = true := by
    intro k
    have hsum := gridPhaseSum_mod4_ind k g0 g1 g2 g3 hl1 hl2 hl3
    have hgm : (2 * maskClashWord (gridPhaseMask k.1) g0 g1 g2 g3) % 4 = 2 := by
      have hm_bits : ∀ j : Fin 10, (gridPhaseMask j.1 &&& 1) = 0 ∧ (gridPhaseMask j.1 &&& 32) = 32 := by decide
      have hb0 := (hm_bits k).1
      have hb5 := (hm_bits k).2
      simp only [maskClashWord, hb0, hb5, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have h32 : (32 != 0) = true := rfl
      simp only [h32, ↓reduceIte]
      cases b1 : ((gridPhaseMask k.1 &&& 2) != 0) <;>
      cases b2 : ((gridPhaseMask k.1 &&& 4) != 0) <;>
      cases b3 : ((gridPhaseMask k.1 &&& 8) != 0) <;>
      cases b4 : ((gridPhaseMask k.1 &&& 16) != 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hgm] at hsum
    have he := sympBasis_line_phase_even hb
    match k with
    | ⟨0, _⟩ => exact xor6_true_of_sum_mod4 (he 0 (by decide)) (he 4 (by decide)) (he 11 (by decide)) (he 1 (by decide)) (he 3 (by decide)) (he 9 (by decide)) hsum
    | ⟨1, _⟩ => exact xor6_true_of_sum_mod4 (he 0 (by decide)) (he 5 (by decide)) (he 12 (by decide)) (he 2 (by decide)) (he 3 (by decide)) (he 10 (by decide)) hsum
    | ⟨2, _⟩ => exact xor6_true_of_sum_mod4 (he 1 (by decide)) (he 8 (by decide)) (he 12 (by decide)) (he 2 (by decide)) (he 7 (by decide)) (he 11 (by decide)) hsum
    | ⟨3, _⟩ => exact xor6_true_of_sum_mod4 (he 1 (by decide)) (he 6 (by decide)) (he 10 (by decide)) (he 0 (by decide)) (he 7 (by decide)) (he 13 (by decide)) hsum
    | ⟨4, _⟩ => exact xor6_true_of_sum_mod4 (he 2 (by decide)) (he 6 (by decide)) (he 9 (by decide)) (he 0 (by decide)) (he 8 (by decide)) (he 14 (by decide)) hsum
    | ⟨5, _⟩ => exact xor6_true_of_sum_mod4 (he 3 (by decide)) (he 7 (by decide)) (he 14 (by decide)) (he 4 (by decide)) (he 6 (by decide)) (he 12 (by decide)) hsum
    | ⟨6, _⟩ => exact xor6_true_of_sum_mod4 (he 3 (by decide)) (he 8 (by decide)) (he 13 (by decide)) (he 5 (by decide)) (he 6 (by decide)) (he 11 (by decide)) hsum
    | ⟨7, _⟩ => exact xor6_true_of_sum_mod4 (he 4 (by decide)) (he 2 (by decide)) (he 13 (by decide)) (he 5 (by decide)) (he 1 (by decide)) (he 14 (by decide)) hsum
    | ⟨8, _⟩ => exact xor6_true_of_sum_mod4 (he 5 (by decide)) (he 7 (by decide)) (he 9 (by decide)) (he 4 (by decide)) (he 8 (by decide)) (he 10 (by decide)) hsum
    | ⟨9, _⟩ => exact xor6_true_of_sum_mod4 (he 9 (by decide)) (he 13 (by decide)) (he 12 (by decide)) (he 10 (by decide)) (he 14 (by decide)) (he 11 (by decide)) hsum
  have hall10 : all10GridsOdd (linearDoilySign g0 g1 g2 g3) = true := by
    simp only [all10GridsOdd, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hgrid ⟨0, by decide⟩, hgrid ⟨1, by decide⟩⟩, hgrid ⟨2, by decide⟩⟩,
      hgrid ⟨3, by decide⟩⟩, hgrid ⟨4, by decide⟩⟩, hgrid ⟨5, by decide⟩⟩,
      hgrid ⟨6, by decide⟩⟩, hgrid ⟨7, by decide⟩⟩, hgrid ⟨8, by decide⟩⟩, hgrid ⟨9, by decide⟩⟩
  have hcohom := t6a_gq22_cohomology_exactness (linearDoilySign g0 g1 g2 g3) hall10
  have hall15 : all15PhaseSum g0 g1 g2 g3 % 4 = 2 := by
    have h := all15PhaseSum_mod4_ind g0 g1 g2 g3 hl1 hl2 hl3
    omega
  have hodd_nc : negCountOfSign (linearDoilySign g0 g1 g2 g3) % 2 = 1 := by
    have he := sympBasis_line_phase_even hb
    have q0 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 0) (he 0 (by decide))
    have q1 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 1) (he 1 (by decide))
    have q2 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 2) (he 2 (by decide))
    have q3 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 3) (he 3 (by decide))
    have q4 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 4) (he 4 (by decide))
    have q5 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 5) (he 5 (by decide))
    have q6 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 6) (he 6 (by decide))
    have q7 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 7) (he 7 (by decide))
    have q8 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 8) (he 8 (by decide))
    have q9 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 9) (he 9 (by decide))
    have q10 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 10) (he 10 (by decide))
    have q11 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 11) (he 11 (by decide))
    have q12 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 12) (he 12 (by decide))
    have q13 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 13) (he 13 (by decide))
    have q14 := even_phase_eq_two_neg (linePhase g0 g1 g2 g3 14) (he 14 (by decide))
    simp only [all15PhaseSum] at hall15
    simp only [negCountOfSign, linearDoilySign, tripleNeg, linePhase, stdLineEndpoints] at *
    omega
  exact ⟨hall10, hcohom.2.2.1, hcohom.2.2.2.1, hodd_nc, hcohom.2.2.2.2.1, hcohom.2.2.2.2.2.1⟩

/-! ### Part 3. All-`N` Quadratic-Twist Coboundary Law & Parity-Lock Rupture (`T6c`) -/

/-- The 16 non-degenerate quadratic forms `q_c : F_2^4 → Bool` (`c ∈ 0..15`) polarizing to the
    canonical `W(3,2)` symplectic form. -/
@[expose] public def qform4Bit (c m : Nat) : Bool :=
  let q0 := xor (((m &&& 1) != 0) && ((m &&& 2) != 0)) (((m &&& 4) != 0) && ((m &&& 8) != 0))
  let l0 := ((c &&& 1) != 0) && ((m &&& 1) != 0)
  let l1 := ((c &&& 2) != 0) && ((m &&& 2) != 0)
  let l2 := ((c &&& 4) != 0) && ((m &&& 4) != 0)
  let l3 := ((c &&& 8) != 0) && ((m &&& 8) != 0)
  xor q0 (xor (xor l0 l1) (xor l2 l3))

/-- Quadratic-twisted point word `P̃(m) = P(m) ⊕ (q_c(m) · p)`. -/
@[expose] public def quadWord (g0 g1 g2 g3 p : PauliWord) (c m : Nat) : PauliWord :=
  let w := wordOfBasis m g0 g1 g2 g3
  if qform4Bit c m then xorWord w p else w

/-- Sign of line `i ∈ 0..14` in the quadratic-twisted doily `(g0, g1, g2, g3, p, c)`. -/
@[expose] public def quadDoilySign (g0 g1 g2 g3 p : PauliWord) (c i : Nat) : Bool :=
  let (a, b, _) := stdLineEndpoints i
  tripleNeg (quadWord g0 g1 g2 g3 p c a) (quadWord g0 g1 g2 g3 p c b)

/-- Point switch `s_{q,p}(m) = q_c(m) && tripleNeg(P(m), p)` induced by twisting by pole `p`. -/
@[expose] public def quadTwistSwitch (g0 g1 g2 g3 p : PauliWord) (c m : Nat) : Bool :=
  qform4Bit c m && tripleNeg (wordOfBasis m g0 g1 g2 g3) p

private theorem p1_twist_left (a b c : Pauli1) :
    (Pauli1.phase a c + Pauli1.phase (Pauli1.xor a c) b) % 4 =
      (Pauli1.phase a b + Pauli1.phase (Pauli1.xor a b) c + 2 * Pauli1.clash c b) % 4 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem p1_twist_right (a b c : Pauli1) :
    (Pauli1.phase b c + Pauli1.phase a (Pauli1.xor b c)) % 4 =
      (Pauli1.phase a b + Pauli1.phase (Pauli1.xor a b) c) % 4 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem p1_twist_both (a b c : Pauli1) :
    (Pauli1.phase a c + Pauli1.phase b c + Pauli1.phase (Pauli1.xor a c) (Pauli1.xor b c)) % 4 =
      (Pauli1.phase a b + 2 * Pauli1.clash c b) % 4 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem phaseSum_twist_left :
    ∀ u v p : PauliWord, u.length = v.length → u.length = p.length →
      (phaseSum u p + phaseSum (xorWord u p) v) % 4 =
        (phaseSum u v + phaseSum (xorWord u v) p + 2 * clashCount p v) % 4
  | [], [], [], _, _ => rfl
  | a :: us, b :: vs, c :: ps, h1, h2 => by
      have ih := phaseSum_twist_left us vs ps (Nat.succ.inj h1) (Nat.succ.inj h2)
      have h1s := p1_twist_left a b c
      simp only [phaseSum, xorWord, clashCount] at *
      omega
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2

private theorem phaseSum_twist_right :
    ∀ u v p : PauliWord, u.length = v.length → u.length = p.length →
      (phaseSum v p + phaseSum u (xorWord v p)) % 4 =
        (phaseSum u v + phaseSum (xorWord u v) p) % 4
  | [], [], [], _, _ => rfl
  | a :: us, b :: vs, c :: ps, h1, h2 => by
      have ih := phaseSum_twist_right us vs ps (Nat.succ.inj h1) (Nat.succ.inj h2)
      have h1s := p1_twist_right a b c
      simp only [phaseSum, xorWord] at *
      omega
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2

private theorem phaseSum_twist_both :
    ∀ u v p : PauliWord, u.length = v.length → u.length = p.length →
      (phaseSum u p + phaseSum v p + phaseSum (xorWord u p) (xorWord v p)) % 4 =
        (phaseSum u v + 2 * clashCount p v) % 4
  | [], [], [], _, _ => rfl
  | a :: us, b :: vs, c :: ps, h1, h2 => by
      have ih := phaseSum_twist_both us vs ps (Nat.succ.inj h1) (Nat.succ.inj h2)
      have h1s := p1_twist_both a b c
      simp only [phaseSum, xorWord, clashCount] at *
      omega
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2

public theorem wordOfBasis_length (m : Nat) :
    ∀ g0 g1 g2 g3 : PauliWord,
      g0.length = g1.length → g0.length = g2.length → g0.length = g3.length →
      (wordOfBasis m g0 g1 g2 g3).length = g0.length
  | [], [], [], [], _, _, _ => rfl
  | _ :: t0, _ :: t1, _ :: t2, _ :: t3, h1, h2, h3 => by
      simp only [wordOfBasis, List.length_cons]
      rw [wordOfBasis_length m t0 t1 t2 t3 (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)]
  | [], _ :: _, _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, h2, _ => by cases h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by cases h3

private theorem word1_xor_line :
    ∀ (k : Fin 15) (x0 x1 x2 x3 : Pauli1),
      let (a, b, c) := stdLineEndpoints k.1
      Pauli1.xor (word1OfMask x0 x1 x2 x3 a) (word1OfMask x0 x1 x2 x3 b) = word1OfMask x0 x1 x2 x3 c := by
  have hall : (List.range 15).all (fun k =>
      let (a, b, c) := stdLineEndpoints k
      Pauli1.all.all fun x0 => Pauli1.all.all fun x1 => Pauli1.all.all fun x2 => Pauli1.all.all fun x3 =>
        Pauli1.xor (word1OfMask x0 x1 x2 x3 a) (word1OfMask x0 x1 x2 x3 b) == word1OfMask x0 x1 x2 x3 c) = true := by
    decide
  intro k x0 x1 x2 x3
  exact beq_iff_eq.mp (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _
    (forall_lt_of_range 15 _ hall k.1 k.2) x0) x1) x2) x3)

private theorem wordOfBasis_xor_line (i : Nat) (hi : i < 15) :
    ∀ g0 g1 g2 g3 : PauliWord,
      g0.length = g1.length → g0.length = g2.length → g0.length = g3.length →
      let (a, b, c) := stdLineEndpoints i
      xorWord (wordOfBasis a g0 g1 g2 g3) (wordOfBasis b g0 g1 g2 g3) = wordOfBasis c g0 g1 g2 g3
  | [], [], [], [], _, _, _ => by simp [wordOfBasis, xorWord]
  | a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3, h1, h2, h3 => by
      have ih := wordOfBasis_xor_line i hi t0 t1 t2 t3 (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)
      have hs := word1_xor_line ⟨i, hi⟩ a0 a1 a2 a3
      simp only [wordOfBasis, xorWord] at *
      rw [hs, ih]
  | [], _ :: _, _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, h2, _ => by cases h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by cases h3

private theorem clash1_word1_pole :
    ∀ (k : Fin 16) (x0 x1 x2 x3 y : Pauli1),
      Pauli1.clash (word1OfMask x0 x1 x2 x3 k.1) y % 2 =
        ((if (k.1 &&& 1) != 0 then Pauli1.clash x0 y else 0) +
         (if (k.1 &&& 2) != 0 then Pauli1.clash x1 y else 0) +
         (if (k.1 &&& 4) != 0 then Pauli1.clash x2 y else 0) +
         (if (k.1 &&& 8) != 0 then Pauli1.clash x3 y else 0)) % 2 := by
  have hall : (List.range 16).all (fun k =>
      Pauli1.all.all fun x0 => Pauli1.all.all fun x1 => Pauli1.all.all fun x2 =>
      Pauli1.all.all fun x3 => Pauli1.all.all fun y =>
        Pauli1.clash (word1OfMask x0 x1 x2 x3 k) y % 2 ==
          ((if (k &&& 1) != 0 then Pauli1.clash x0 y else 0) +
           (if (k &&& 2) != 0 then Pauli1.clash x1 y else 0) +
           (if (k &&& 4) != 0 then Pauli1.clash x2 y else 0) +
           (if (k &&& 8) != 0 then Pauli1.clash x3 y else 0)) % 2) = true := by
    decide
  intro k x0 x1 x2 x3 y
  exact beq_iff_eq.mp (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _ (forall_pauli1 _
    (forall_lt_of_range 16 _ hall k.1 k.2) x0) x1) x2) x3) y)

private theorem clash_wordOfBasis_pole (m : Nat) (hm : m < 16) :
    ∀ g0 g1 g2 g3 p : PauliWord,
      g0.length = g1.length → g0.length = g2.length → g0.length = g3.length → g0.length = p.length →
      clashCount (wordOfBasis m g0 g1 g2 g3) p % 2 =
        ((if (m &&& 1) != 0 then clashCount g0 p else 0) +
         (if (m &&& 2) != 0 then clashCount g1 p else 0) +
         (if (m &&& 4) != 0 then clashCount g2 p else 0) +
         (if (m &&& 8) != 0 then clashCount g3 p else 0)) % 2
  | [], [], [], [], [], _, _, _, _ => by simp [wordOfBasis, clashCount]
  | a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3, q :: ps, h1, h2, h3, h4 => by
      have ih := clash_wordOfBasis_pole m hm t0 t1 t2 t3 ps
        (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3) (Nat.succ.inj h4)
      have hs := clash1_word1_pole ⟨m, hm⟩ a0 a1 a2 a3 q
      simp only [wordOfBasis, clashCount] at *
      cases b0 : ((m &&& 1) != 0) <;> cases b1 : ((m &&& 2) != 0) <;>
      cases b2 : ((m &&& 4) != 0) <;> cases b3 : ((m &&& 8) != 0) <;>
      simp only [b0, b1, b2, b3, Bool.false_eq_true, ↓reduceIte] at hs ih ⊢ <;> omega
  | [], _ :: _, _, _, _, h1, _, _, _ => by cases h1
  | _ :: _, [], _, _, _, h1, _, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, _, h2, _, _ => by cases h2
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h3, _ => by cases h3
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, h4 => by cases h4

private theorem qform4Bit_line_linear :
    ∀ (c : Fin 16) (k : Fin 15),
      let (a, b, d) := stdLineEndpoints k.1
      xor (qform4Bit c.1 a) (qform4Bit c.1 b) = qform4Bit c.1 d := by
  decide

private theorem phase_xor_eq_of_mod4 {p1 p2 p3 p4 : Nat}
    (e1 : p1 % 2 = 0) (e2 : p2 % 2 = 0) (e3 : p3 % 2 = 0) (e4 : p4 % 2 = 0)
    (h : (p1 + p2) % 4 = (p3 + p4) % 4) :
    (p2 % 4 == 2) = xor (p3 % 4 == 2) (xor (p1 % 4 == 2) (p4 % 4 == 2)) := by
  have q1 := even_phase_eq_two_neg p1 e1
  have q2 := even_phase_eq_two_neg p2 e2
  have q3 := even_phase_eq_two_neg p3 e3
  have q4 := even_phase_eq_two_neg p4 e4
  cases b1 : (p1 % 4 == 2) <;> cases b2 : (p2 % 4 == 2) <;>
  cases b3 : (p3 % 4 == 2) <;> cases b4 : (p4 % 4 == 2) <;>
  simp only [b1, b2, b3, b4, Bool.false_eq_true, ↓reduceIte] at q1 q2 q3 q4 ⊢ <;>
  try rfl
  all_goals omega

private theorem phase_xor3_eq_of_mod4 {p1 p2 p3 p4 : Nat}
    (e1 : p1 % 2 = 0) (e2 : p2 % 2 = 0) (e3 : p3 % 2 = 0) (e4 : p4 % 2 = 0)
    (h : (p1 + p2 + p3) % 4 = p4 % 4) :
    (p3 % 4 == 2) = xor (p4 % 4 == 2) (xor (p1 % 4 == 2) (p2 % 4 == 2)) := by
  have q1 := even_phase_eq_two_neg p1 e1
  have q2 := even_phase_eq_two_neg p2 e2
  have q3 := even_phase_eq_two_neg p3 e3
  have q4 := even_phase_eq_two_neg p4 e4
  cases b1 : (p1 % 4 == 2) <;> cases b2 : (p2 % 4 == 2) <;>
  cases b3 : (p3 % 4 == 2) <;> cases b4 : (p4 % 4 == 2) <;>
  simp only [b1, b2, b3, b4, Bool.false_eq_true, ↓reduceIte] at q1 q2 q3 q4 ⊢ <;>
  try rfl
  all_goals omega

private theorem xor6_coboundary_cancel (n0 n1 n2 n3 n4 n5 a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool) :
    xor (xor (xor (xor (xor (xor n0 (xor (xor a1 a2) a3)) (xor n1 (xor (xor b1 b2) b3)))
        (xor n2 (xor (xor c1 c2) c3))) (xor n3 (xor (xor a1 b1) c1)))
        (xor n4 (xor (xor a2 b2) c2))) (xor n5 (xor (xor a3 b3) c3)) =
    xor (xor (xor (xor (xor n0 n1) n2) n3) n4) n5 := by
  have hcomm : ∀ x y : Bool, xor x y = xor y x := by intro x y; cases x <;> cases y <;> rfl
  have hassoc : ∀ x y z : Bool, xor (xor x y) z = xor x (xor y z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  have hself : ∀ x : Bool, xor x x = false := by intro x; cases x <;> rfl
  -- Separate the `n`-terms from the `9`-point grid-coboundary sum (pure 9-bool check!)
  have hsep : ∀ (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : Bool),
      xor (xor (xor (xor (xor (xor x0 y0) (xor x1 y1)) (xor x2 y2)) (xor x3 y3)) (xor x4 y4)) (xor x5 y5) =
      xor (xor (xor (xor (xor (xor x0 x1) x2) x3) x4) x5)
          (xor (xor (xor (xor (xor y0 y1) y2) y3) y4) y5) := by
    intro x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5
    have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by
      intro p q r s; cases p <;> cases q <;> cases r <;> cases s <;> rfl
    rw [h4 x0 y0 x1 y1, h4 (xor x0 x1) (xor y0 y1) x2 y2,
        h4 (xor (xor x0 x1) x2) (xor (xor y0 y1) y2) x3 y3,
        h4 (xor (xor (xor x0 x1) x2) x3) (xor (xor (xor y0 y1) y2) y3) x4 y4,
        h4 (xor (xor (xor (xor x0 x1) x2) x3) x4) (xor (xor (xor (xor y0 y1) y2) y3) y4) x5 y5]
  have hgrid0 :
      xor (xor (xor (xor (xor (xor (xor a1 a2) a3) (xor (xor b1 b2) b3)) (xor (xor c1 c2) c3))
        (xor (xor a1 b1) c1)) (xor (xor a2 b2) c2)) (xor (xor a3 b3) c3) = false := by
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases c1 <;> cases c2 <;> cases c3 <;> rfl
  rw [hsep, hgrid0, Bool.xor_false]

private theorem xor3_swap_ab (x y z : Bool) : xor (xor x y) z = xor (xor y x) z := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem xor3_swap_bc (x y z : Bool) : xor (xor x y) z = xor (xor x z) y := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem all10GridsOdd_coboundary_shift (ν s : Nat → Bool)
    (h : all10GridsOdd ν = true) :
    all10GridsOdd (fun i => xor (ν i) (coboundary s i)) = true := by
  have g0 : gridParity (fun i => xor (ν i) (coboundary s i)) 0 = gridParity ν 0 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 2) (s 8) (s 10), xor3_swap_ab (s 6) (s 9) (s 15), xor3_swap_ab (s 2) (s 4) (s 6)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 1) (s 4) (s 5) (s 8) (s 2) (s 10) (s 9) (s 6) (s 15)
  have g1 : gridParity (fun i => xor (ν i) (coboundary s i)) 1 = gridParity ν 1 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 2) (s 12) (s 14), xor3_swap_bc (s 6) (s 11) (s 13), xor3_swap_ab (s 6) (s 13) (s 11),
        xor3_swap_ab (s 2) (s 4) (s 6), xor3_swap_bc (s 5) (s 11) (s 14)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 1) (s 4) (s 5) (s 12) (s 2) (s 14) (s 13) (s 6) (s 11)
  have g2 : gridParity (fun i => xor (ν i) (coboundary s i)) 2 = gridParity ν 2 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 3) (s 12) (s 15), xor3_swap_bc (s 6) (s 11) (s 13), xor3_swap_ab (s 6) (s 13) (s 11),
        xor3_swap_bc (s 13) (s 6) (s 11), xor3_swap_ab (s 3) (s 8) (s 11),
        xor3_swap_bc (s 6) (s 9) (s 15), xor3_swap_ab (s 6) (s 15) (s 9), xor3_swap_bc (s 15) (s 6) (s 9)]
    -- grid2: (1,8,9), (12,3,15), (13,11,6) | (1,12,13), (8,3,11), (9,15,6)
    have h12 : xor (xor (s 15) (s 9)) (s 6) = xor (xor (s 9) (s 15)) (s 6) := xor3_swap_ab _ _ _
    rw [h12]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 1) (s 8) (s 9) (s 12) (s 3) (s 15) (s 13) (s 11) (s 6)
  have g3 : gridParity (fun i => xor (ν i) (coboundary s i)) 3 = gridParity ν 3 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 3) (s 4) (s 7), xor3_swap_ab (s 3) (s 8) (s 11), xor3_swap_ab (s 7) (s 9) (s 14)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 1) (s 8) (s 9) (s 4) (s 3) (s 7) (s 5) (s 11) (s 14)
  have g4 : gridParity (fun i => xor (ν i) (coboundary s i)) 4 = gridParity ν 4 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 3) (s 4) (s 7), xor3_swap_bc (s 5) (s 10) (s 15), xor3_swap_ab (s 3) (s 12) (s 15),
        xor3_swap_bc (s 7) (s 10) (s 13), xor3_swap_ab (s 7) (s 13) (s 10)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 1) (s 12) (s 13) (s 4) (s 3) (s 7) (s 5) (s 15) (s 10)
  have g5 : gridParity (fun i => xor (ν i) (coboundary s i)) 5 = gridParity ν 5 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 3) (s 8) (s 11), xor3_swap_ab (s 7) (s 10) (s 13), xor3_swap_ab (s 3) (s 4) (s 7)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 2) (s 4) (s 6) (s 8) (s 3) (s 11) (s 10) (s 7) (s 13)
  have g6 : gridParity (fun i => xor (ν i) (coboundary s i)) 6 = gridParity ν 6 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 3) (s 12) (s 15), xor3_swap_bc (s 7) (s 9) (s 14), xor3_swap_ab (s 7) (s 14) (s 9),
        xor3_swap_ab (s 3) (s 4) (s 7), xor3_swap_bc (s 6) (s 9) (s 15)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 2) (s 4) (s 6) (s 12) (s 3) (s 15) (s 14) (s 7) (s 9)
  have g7 : gridParity (fun i => xor (ν i) (coboundary s i)) 7 = gridParity ν 7 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 1) (s 12) (s 13), xor3_swap_bc (s 7) (s 9) (s 14), xor3_swap_ab (s 7) (s 14) (s 9),
        xor3_swap_bc (s 14) (s 7) (s 9), xor3_swap_ab (s 1) (s 8) (s 9),
        xor3_swap_ab (s 7) (s 10) (s 13), xor3_swap_bc (s 10) (s 7) (s 13)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 2) (s 8) (s 10) (s 12) (s 1) (s 13) (s 14) (s 9) (s 7)
  have g8 : gridParity (fun i => xor (ν i) (coboundary s i)) 8 = gridParity ν 8 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_ab (s 3) (s 8) (s 11), xor3_swap_ab (s 5) (s 10) (s 15), xor3_swap_bc (s 10) (s 5) (s 15),
        xor3_swap_ab (s 3) (s 12) (s 15), xor3_swap_bc (s 5) (s 11) (s 14), xor3_swap_ab (s 5) (s 14) (s 11),
        xor3_swap_bc (s 14) (s 5) (s 11)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 2) (s 12) (s 14) (s 8) (s 3) (s 11) (s 10) (s 15) (s 5)
  have g9 : gridParity (fun i => xor (ν i) (coboundary s i)) 9 = gridParity ν 9 := by
    simp only [gridParity, coboundary, stdLineEndpoints]
    rw [xor3_swap_bc (s 7) (s 9) (s 14), xor3_swap_ab (s 7) (s 14) (s 9),
        xor3_swap_ab (s 6) (s 11) (s 13), xor3_swap_bc (s 11) (s 6) (s 13),
        xor3_swap_bc (s 5) (s 11) (s 14), xor3_swap_ab (s 7) (s 10) (s 13),
        xor3_swap_bc (s 6) (s 9) (s 15), xor3_swap_ab (s 6) (s 15) (s 9), xor3_swap_bc (s 15) (s 6) (s 9)]
    exact xor6_coboundary_cancel _ _ _ _ _ _ (s 5) (s 10) (s 15) (s 14) (s 7) (s 9) (s 11) (s 13) (s 6)
  simp only [all10GridsOdd, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]
  exact h

/-- Explicit witnesses rupturing the linear parity lock (`N=3`: `4, 6`; `N=4` linear: `11`; `N=5`: `10, 12`). -/
@[expose] public def w3_g0 : PauliWord := [.I, .I, .Z]
@[expose] public def w3_g1 : PauliWord := [.I, .X, .X]
@[expose] public def w3_g2 : PauliWord := [.X, .I, .I]
@[expose] public def w3_g3 : PauliWord := [.Z, .I, .I]
@[expose] public def w3_pole : PauliWord := [.I, .Z, .Z]

@[expose] public def w4_n11_g0 : PauliWord := [.Z, .I, .Z, .Z]
@[expose] public def w4_n11_g1 : PauliWord := [.Z, .Y, .Z, .Y]
@[expose] public def w4_n11_g2 : PauliWord := [.Y, .Y, .Y, .I]
@[expose] public def w4_n11_g3 : PauliWord := [.I, .Z, .I, .Z]

@[expose] public def w5_g0 : PauliWord := [.X, .X, .Z, .X, .I]
@[expose] public def w5_g1 : PauliWord := [.Y, .Z, .I, .Z, .I]
@[expose] public def w5_g2 : PauliWord := [.I, .I, .X, .Z, .X]
@[expose] public def w5_g3 : PauliWord := [.Z, .Y, .I, .I, .Y]
@[expose] public def w5_pole : PauliWord := [.Y, .I, .I, .Z, .X]

/-- `QCB-006` (T6c): **All-`N` Quadratic-Twist Coboundary Law & Parity-Lock Rupture.** -/
public theorem t6c_all_n_quadratic_twist_coboundary_and_rupture :
    (∀ (g0 g1 g2 g3 p : PauliWord), SympBasis g0 g1 g2 g3 →
      g0.length = p.length →
      commuteWord g0 p = true → commuteWord g1 p = true →
      commuteWord g2 p = true → commuteWord g3 p = true →
      ∀ c : Nat, c < 16 →
        let νq := quadDoilySign g0 g1 g2 g3 p c
        let νl := linearDoilySign g0 g1 g2 g3
        let sw := quadTwistSwitch g0 g1 g2 g3 p c
        (∀ i < 15, νq i = xor (νl i) (coboundary sw i)) ∧
        all10GridsOdd νq = true ∧
        (∀ f : Nat → Bool, missesOfSign νq f ≥ 3) ∧
        missesOfSign νq (pointSwitchOfSign νq) = 3 ∧
        3 ≤ negCountOfSign νq ∧ negCountOfSign νq ≤ 12) ∧
    (SympBasis w3_g0 w3_g1 w3_g2 w3_g3 ∧
      negCountOfSign (quadDoilySign w3_g0 w3_g1 w3_g2 w3_g3 w3_pole 0) = 4 ∧
      negCountOfSign (quadDoilySign w3_g0 w3_g1 w3_g2 w3_g3 w3_pole 12) = 6) ∧
    (SympBasis w4_n11_g0 w4_n11_g1 w4_n11_g2 w4_n11_g3 ∧
      negCountOfSign (linearDoilySign w4_n11_g0 w4_n11_g1 w4_n11_g2 w4_n11_g3) = 11) ∧
    (SympBasis w5_g0 w5_g1 w5_g2 w5_g3 ∧
      negCountOfSign (quadDoilySign w5_g0 w5_g1 w5_g2 w5_g3 w5_pole 7) = 10 ∧
      negCountOfSign (quadDoilySign w5_g0 w5_g1 w5_g2 w5_g3 w5_pole 12) = 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g0 g1 g2 g3 p hb hlp hp0 hp1 hp2 hp3 c hc
    dsimp only
    have hl1 := hb.1; have hl2 := hb.2.1; have hl3 := hb.2.2.1
    have hcp : ∀ m < 16, clashCount (wordOfBasis m g0 g1 g2 g3) p % 2 = 0 := by
      intro m hm
      have h := clash_wordOfBasis_pole m hm g0 g1 g2 g3 p hl1 hl2 hl3 hlp
      have e0 : clashCount g0 p % 2 = 0 := by simp [commuteWord] at hp0; exact hp0
      have e1 : clashCount g1 p % 2 = 0 := by simp [commuteWord] at hp1; exact hp1
      have e2 : clashCount g2 p % 2 = 0 := by simp [commuteWord] at hp2; exact hp2
      have e3 : clashCount g3 p % 2 = 0 := by simp [commuteWord] at hp3; exact hp3
      cases b0 : ((m &&& 1) != 0) <;> cases b1 : ((m &&& 2) != 0) <;>
      cases b2 : ((m &&& 4) != 0) <;> cases b3 : ((m &&& 8) != 0) <;>
      simp only [b0, b1, b2, b3, Bool.false_eq_true, ↓reduceIte] at h <;> omega
    have hline : ∀ i < 15,
        quadDoilySign g0 g1 g2 g3 p c i =
          xor (linearDoilySign g0 g1 g2 g3 i) (coboundary (quadTwistSwitch g0 g1 g2 g3 p c) i) := by
      intro i hi
      have habc_lt : let (a, b, d) := stdLineEndpoints i; a < 16 ∧ b < 16 ∧ d < 16 := by
        have : ∀ k : Fin 15, let (a, b, d) := stdLineEndpoints k.1; a < 16 ∧ b < 16 ∧ d < 16 := by decide
        exact this ⟨i, hi⟩
      have hqlin := qform4Bit_line_linear ⟨c, hc⟩ ⟨i, hi⟩
      have hwx := wordOfBasis_xor_line i hi g0 g1 g2 g3 hl1 hl2 hl3
      have hlp_ev := sympBasis_line_phase_even hb i hi
      simp only [quadDoilySign, linearDoilySign, coboundary, quadTwistSwitch, quadWord, linePhase] at *
      generalize stdLineEndpoints i = e at habc_lt hqlin hwx hlp_ev ⊢
      rcases e with ⟨a, b, d⟩
      rcases habc_lt with ⟨ha, hb_lt, hd⟩
      let wa := wordOfBasis a g0 g1 g2 g3
      let wb := wordOfBasis b g0 g1 g2 g3
      let wd := wordOfBasis d g0 g1 g2 g3
      have hwa_len : wa.length = g0.length := wordOfBasis_length a g0 g1 g2 g3 hl1 hl2 hl3
      have hwb_len : wb.length = g0.length := wordOfBasis_length b g0 g1 g2 g3 hl1 hl2 hl3
      have he_ab : phaseSum wa wb % 2 = 0 := hlp_ev
      have he_ap : phaseSum wa p % 2 = 0 := by rw [phaseSum_parity_eq_clashCount]; exact hcp a ha
      have he_bp : phaseSum wb p % 2 = 0 := by rw [phaseSum_parity_eq_clashCount]; exact hcp b hb_lt
      have he_dp : phaseSum wd p % 2 = 0 := by rw [phaseSum_parity_eq_clashCount]; exact hcp d hd
      have hcl_pb : clashCount p wb % 2 = 0 := by rw [clash_symm_aux]; exact hcp b hb_lt
      cases hqa : qform4Bit c a <;> cases hqb : qform4Bit c b
      · have hqd : qform4Bit c d = false := by rw [← hqlin, hqa, hqb]; rfl
        simp [hqd]
      · have hqd : qform4Bit c d = true := by rw [← hqlin, hqa, hqb]; rfl
        simp only [hqd, Bool.false_and, Bool.true_and, Bool.false_xor, ↓reduceIte, tripleNeg]
        have htr := phaseSum_twist_right wa wb p (by rw [hwa_len, hwb_len]) (by rw [hwa_len, hlp])
        have hwx' : xorWord wa wb = wd := hwx
        rw [hwx'] at htr
        have he_new : phaseSum wa (xorWord wb p) % 2 = 0 := by omega
        exact phase_xor_eq_of_mod4 he_bp he_new he_ab he_dp htr
      · have hqd : qform4Bit c d = true := by rw [← hqlin, hqa, hqb]; rfl
        simp only [hqd, Bool.false_and, Bool.true_and, Bool.xor_false, ↓reduceIte, tripleNeg]
        have htl := phaseSum_twist_left wa wb p (by rw [hwa_len, hwb_len]) (by rw [hwa_len, hlp])
        have hwx' : xorWord wa wb = wd := hwx
        rw [hwx'] at htl
        have htl2 : (phaseSum wa p + phaseSum (xorWord wa p) wb) % 4 =
            (phaseSum wa wb + phaseSum wd p) % 4 := by omega
        have he_new : phaseSum (xorWord wa p) wb % 2 = 0 := by omega
        exact phase_xor_eq_of_mod4 he_ap he_new he_ab he_dp htl2
      · have hqd : qform4Bit c d = false := by rw [← hqlin, hqa, hqb]; rfl
        simp only [hqd, Bool.false_and, Bool.true_and, Bool.xor_false, ↓reduceIte, tripleNeg]
        have htb := phaseSum_twist_both wa wb p (by rw [hwa_len, hwb_len]) (by rw [hwa_len, hlp])
        have htb2 : (phaseSum wa p + phaseSum wb p + phaseSum (xorWord wa p) (xorWord wb p)) % 4 =
            phaseSum wa wb % 4 := by omega
        have he_new : phaseSum (xorWord wa p) (xorWord wb p) % 2 = 0 := by omega
        exact phase_xor3_eq_of_mod4 he_ap he_bp he_new he_ab htb2
    have hlin_odd := (t6b_all_n_linear_doily_rigidity_and_parity_lock g0 g1 g2 g3 hb).1
    have hshift_odd := all10GridsOdd_coboundary_shift (linearDoilySign g0 g1 g2 g3)
      (quadTwistSwitch g0 g1 g2 g3 p c) hlin_odd
    have hq_odd : all10GridsOdd (quadDoilySign g0 g1 g2 g3 p c) = true := by
      have heq_gp : ∀ k < 10,
          gridParity (quadDoilySign g0 g1 g2 g3 p c) k =
          gridParity (fun i => xor (linearDoilySign g0 g1 g2 g3 i)
            (coboundary (quadTwistSwitch g0 g1 g2 g3 p c) i)) k := by
        intro k hk
        match k with
        | 0 => simp only [gridParity, hline 0 (by decide), hline 4 (by decide), hline 11 (by decide),
                hline 1 (by decide), hline 3 (by decide), hline 9 (by decide)]
        | 1 => simp only [gridParity, hline 0 (by decide), hline 5 (by decide), hline 12 (by decide),
                hline 2 (by decide), hline 3 (by decide), hline 10 (by decide)]
        | 2 => simp only [gridParity, hline 1 (by decide), hline 8 (by decide), hline 12 (by decide),
                hline 2 (by decide), hline 7 (by decide), hline 11 (by decide)]
        | 3 => simp only [gridParity, hline 1 (by decide), hline 6 (by decide), hline 10 (by decide),
                hline 0 (by decide), hline 7 (by decide), hline 13 (by decide)]
        | 4 => simp only [gridParity, hline 2 (by decide), hline 6 (by decide), hline 9 (by decide),
                hline 0 (by decide), hline 8 (by decide), hline 14 (by decide)]
        | 5 => simp only [gridParity, hline 3 (by decide), hline 7 (by decide), hline 14 (by decide),
                hline 4 (by decide), hline 6 (by decide), hline 12 (by decide)]
        | 6 => simp only [gridParity, hline 3 (by decide), hline 8 (by decide), hline 13 (by decide),
                hline 5 (by decide), hline 6 (by decide), hline 11 (by decide)]
        | 7 => simp only [gridParity, hline 4 (by decide), hline 2 (by decide), hline 13 (by decide),
                hline 5 (by decide), hline 1 (by decide), hline 14 (by decide)]
        | 8 => simp only [gridParity, hline 5 (by decide), hline 7 (by decide), hline 9 (by decide),
                hline 4 (by decide), hline 8 (by decide), hline 10 (by decide)]
        | 9 => simp only [gridParity, hline 9 (by decide), hline 13 (by decide), hline 12 (by decide),
                hline 10 (by decide), hline 14 (by decide), hline 11 (by decide)]
        | _ + 10 => omega
      simp only [all10GridsOdd,
        heq_gp 0 (by decide), heq_gp 1 (by decide), heq_gp 2 (by decide), heq_gp 3 (by decide),
        heq_gp 4 (by decide), heq_gp 5 (by decide), heq_gp 6 (by decide), heq_gp 7 (by decide),
        heq_gp 8 (by decide), heq_gp 9 (by decide)]
      exact hshift_odd
    have hco := t6a_gq22_cohomology_exactness (quadDoilySign g0 g1 g2 g3 p c) hq_odd
    exact ⟨hline, hq_odd, hco.2.2.1, hco.2.2.2.1, hco.2.2.2.2.1, hco.2.2.2.2.2.1⟩
  · refine ⟨⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide⟩
  · refine ⟨⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      by decide⟩
  · refine ⟨⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide⟩

/-! ### Part 4. Exhaustive 3-Qubit & 4-Qubit Doily Censuses and `{10, 12}` Lacunary Gap (`T6d`) -/

/-- Single-qubit `C_3` cyclic permutation `X → Y → Z → X` (fixes `I`). -/
@[expose] public def cyc1 : Pauli1 → Pauli1
  | .I => .I | .X => .Y | .Y => .Z | .Z => .X

/-- Single-qubit `X ↔ Y` swap (fixes `I` and `Z`). -/
@[expose] public def swapXY1 : Pauli1 → Pauli1
  | .I => .I | .X => .Y | .Y => .X | .Z => .Z

/-- Apply `cyc1` `k` times (`k ∈ 0..2`). -/
@[expose] public def cycPow1 (k : Nat) (p : Pauli1) : Pauli1 :=
  match k % 3 with
  | 1 => cyc1 p
  | 2 => cyc1 (cyc1 p)
  | _ => p

/-- Apply `g : Sym4` to a 4-qubit Pauli word `[a0, a1, a2, a3]`. -/
@[expose] public def applySym4Word (g : Sym4) : PauliWord → PauliWord
  | [a0, a1, a2, a3] =>
      let tr (c : Nat) (x : Pauli1) : Pauli1 :=
        let v := cycPow1 c x
        if g.doXY then swapXY1 v else v
      let s0 := tr g.c0 a0
      let s1 := tr g.c1 a1
      let s2 := tr g.c2 a2
      let s3 := tr g.c3 a3
      let atDest (d : Nat) : Pauli1 :=
        if g.p0 == d then s0
        else if g.p1 == d then s1
        else if g.p2 == d then s2
        else s3
      [atDest 0, atDest 1, atDest 2, atDest 3]
  | _ => []

/-- Apply `g : Sym4` to an 8-bit 4-qubit code (`SanigaGeometries.encode4` format). -/
@[expose] public def applySym4Code (g : Sym4) (u : Nat) : Nat :=
  encode4 (applySym4Word g (decode4 u))

private theorem cyc1_preserves :
    ∀ p q : Pauli1,
      Pauli1.clash (cyc1 p) (cyc1 q) = Pauli1.clash p q ∧
      Pauli1.phase (cyc1 p) (cyc1 q) = Pauli1.phase p q ∧
      Pauli1.xor (cyc1 p) (cyc1 q) = cyc1 (Pauli1.xor p q) := by
  intro p q; cases p <;> cases q <;> decide

private theorem cycPow1_preserves (k : Nat) (p q : Pauli1) :
    Pauli1.clash (cycPow1 k p) (cycPow1 k q) = Pauli1.clash p q ∧
    Pauli1.phase (cycPow1 k p) (cycPow1 k q) = Pauli1.phase p q ∧
    Pauli1.xor (cycPow1 k p) (cycPow1 k q) = cycPow1 k (Pauli1.xor p q) := by
  have h1 := cyc1_preserves
  simp only [cycPow1]
  match k % 3 with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact h1 p q
  | 2 =>
      have a := h1 p q
      have b := h1 (cyc1 p) (cyc1 q)
      exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans (congrArg cyc1 a.2.2)⟩
  | _ + 3 => exact ⟨rfl, rfl, rfl⟩

private theorem swapXY1_preserves :
    ∀ p q : Pauli1,
      Pauli1.clash (swapXY1 p) (swapXY1 q) = Pauli1.clash p q ∧
      Pauli1.phase (swapXY1 p) (swapXY1 q) % 4 = (Pauli1.phase p q + 2 * Pauli1.clash p q) % 4 ∧
      Pauli1.xor (swapXY1 p) (swapXY1 q) = swapXY1 (Pauli1.xor p q) := by
  intro p q; cases p <;> cases q <;> decide

/-- A `Sym4` element is valid iff `(p0, p1, p2, p3)` is a permutation of `(0, 1, 2, 3)`. -/
@[expose] public def Sym4.isValidPerm (g : Sym4) : Bool :=
  (g.p0 == 0 || g.p1 == 0 || g.p2 == 0 || g.p3 == 0) &&
  (g.p0 == 1 || g.p1 == 1 || g.p2 == 1 || g.p3 == 1) &&
  (g.p0 == 2 || g.p1 == 2 || g.p2 == 2 || g.p3 == 2) &&
  (g.p0 == 3 || g.p1 == 3 || g.p2 == 3 || g.p3 == 3)

/-- Pure algebraic invariance theorem: EVERY valid `g : Sym4` preserves multi-qubit XOR,
    commutation (`commuteWord`), and commuting triple sign (`tripleNeg`) on ALL 4-qubit Pauli words! -/
public theorem sym4_preserves_comm_and_sign (g : Sym4) (hg : g.isValidPerm = true)
    (a0 a1 a2 a3 b0 b1 b2 b3 : Pauli1) :
    let u := [a0, a1, a2, a3]
    let v := [b0, b1, b2, b3]
    applySym4Word g (xorWord u v) = xorWord (applySym4Word g u) (applySym4Word g v) ∧
    commuteWord (applySym4Word g u) (applySym4Word g v) = commuteWord u v ∧
    (commuteWord u v = true →
      tripleNeg (applySym4Word g u) (applySym4Word g v) = tripleNeg u v) := by
  let f (s : Nat) (x : Pauli1) : Pauli1 :=
    let c := match s with | 0 => g.c0 | 1 => g.c1 | 2 => g.c2 | _ => g.c3
    let v := cycPow1 c x
    if g.doXY then swapXY1 v else v
  have hf_xor : ∀ s x y, f s (Pauli1.xor x y) = Pauli1.xor (f s x) (f s y) := by
    intro s x y; simp only [f]
    have hc := (cycPow1_preserves (match s with | 0 => g.c0 | 1 => g.c1 | 2 => g.c2 | _ => g.c3) x y).2.2
    cases g.doXY
    · simp [hc]
    · simp [hc, (swapXY1_preserves _ _).2.2]
  have hf_cl : ∀ s x y, Pauli1.clash (f s x) (f s y) = Pauli1.clash x y := by
    intro s x y; simp only [f]
    have hc := (cycPow1_preserves (match s with | 0 => g.c0 | 1 => g.c1 | 2 => g.c2 | _ => g.c3) x y).1
    cases g.doXY
    · simp [hc]
    · simp [hc, (swapXY1_preserves _ _).1]
  have hf_ph : ∀ s x y, Pauli1.phase (f s x) (f s y) % 4 =
      (Pauli1.phase x y + (if g.doXY then 2 * Pauli1.clash x y else 0)) % 4 := by
    intro s x y; simp only [f]
    have hc := cycPow1_preserves (match s with | 0 => g.c0 | 1 => g.c1 | 2 => g.c2 | _ => g.c3) x y
    cases g.doXY
    · simp [hc.2.1]
    · simp only [↓reduceIte]
      rw [(swapXY1_preserves _ _).2.1, hc.1, hc.2.1]
  have hperm : ∀ (v0 v1 v2 v3 : Nat),
      (if g.p0 == 0 then v0 else if g.p1 == 0 then v1 else if g.p2 == 0 then v2 else v3) +
      (if g.p0 == 1 then v0 else if g.p1 == 1 then v1 else if g.p2 == 1 then v2 else v3) +
      (if g.p0 == 2 then v0 else if g.p1 == 2 then v1 else if g.p2 == 2 then v2 else v3) +
      (if g.p0 == 3 then v0 else if g.p1 == 3 then v1 else if g.p2 == 3 then v2 else v3) =
      v0 + v1 + v2 + v3 := by
    intro v0 v1 v2 v3
    simp only [Sym4.isValidPerm, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
    rcases hg with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hcases : ∀ p0 p1 p2 p3 : Nat,
        (p0 = 0 ∨ p1 = 0 ∨ p2 = 0 ∨ p3 = 0) →
        (p0 = 1 ∨ p1 = 1 ∨ p2 = 1 ∨ p3 = 1) →
        (p0 = 2 ∨ p1 = 2 ∨ p2 = 2 ∨ p3 = 2) →
        (p0 = 3 ∨ p1 = 3 ∨ p2 = 3 ∨ p3 = 3) →
        (if p0 == 0 then v0 else if p1 == 0 then v1 else if p2 == 0 then v2 else v3) +
        (if p0 == 1 then v0 else if p1 == 1 then v1 else if p2 == 1 then v2 else v3) +
        (if p0 == 2 then v0 else if p1 == 2 then v1 else if p2 == 2 then v2 else v3) +
        (if p0 == 3 then v0 else if p1 == 3 then v1 else if p2 == 3 then v2 else v3) =
        v0 + v1 + v2 + v3 := by
      intro p0 p1 p2 p3 c0 c1 c2 c3
      rcases c0 with rfl | rfl | rfl | rfl <;>
      rcases c1 with h1 | h1 | h1 | h1 <;>
      (try cases h1) <;>
      rcases c2 with h2 | h2 | h2 | h2 <;>
      (try cases h2) <;>
      rcases c3 with h3 | h3 | h3 | h3 <;>
      (try cases h3) <;>
      (simp only [beq_iff_eq, ↓reduceIte, Nat.reduceEqDiff]; try omega)
    exact hcases g.p0 g.p1 g.p2 g.p3
      (by rcases h0 with ((a | b) | c) | d; exact Or.inl a; exact Or.inr (Or.inl b); exact Or.inr (Or.inr (Or.inl c)); exact Or.inr (Or.inr (Or.inr d)))
      (by rcases h1 with ((a | b) | c) | d; exact Or.inl a; exact Or.inr (Or.inl b); exact Or.inr (Or.inr (Or.inl c)); exact Or.inr (Or.inr (Or.inr d)))
      (by rcases h2 with ((a | b) | c) | d; exact Or.inl a; exact Or.inr (Or.inl b); exact Or.inr (Or.inr (Or.inl c)); exact Or.inr (Or.inr (Or.inr d)))
      (by rcases h3 with ((a | b) | c) | d; exact Or.inl a; exact Or.inr (Or.inl b); exact Or.inr (Or.inr (Or.inl c)); exact Or.inr (Or.inr (Or.inr d)))
  have hbin_atD : ∀ {α : Type} (F : Pauli1 → Pauli1 → α) (d : Nat)
      (x0 x1 x2 x3 y0 y1 y2 y3 : Pauli1),
      F (if g.p0 == d then x0 else if g.p1 == d then x1 else if g.p2 == d then x2 else x3)
        (if g.p0 == d then y0 else if g.p1 == d then y1 else if g.p2 == d then y2 else y3) =
      (if g.p0 == d then F x0 y0 else if g.p1 == d then F x1 y1 else if g.p2 == d then F x2 y2 else F x3 y3) := by
    intro α F d x0 x1 x2 x3 y0 y1 y2 y3
    cases h0 : (g.p0 == d)
    · cases h1 : (g.p1 == d)
      · cases h2 : (g.p2 == d) <;> simp
      · simp
    · simp
  have hcl_eq : clashCount (applySym4Word g [a0, a1, a2, a3]) (applySym4Word g [b0, b1, b2, b3]) =
      clashCount [a0, a1, a2, a3] [b0, b1, b2, b3] := by
    have hval := hperm (Pauli1.clash (f 0 a0) (f 0 b0)) (Pauli1.clash (f 1 a1) (f 1 b1))
      (Pauli1.clash (f 2 a2) (f 2 b2)) (Pauli1.clash (f 3 a3) (f 3 b3))
    have hsplit : clashCount (applySym4Word g [a0, a1, a2, a3]) (applySym4Word g [b0, b1, b2, b3]) =
        (if g.p0 == 0 then Pauli1.clash (f 0 a0) (f 0 b0) else if g.p1 == 0 then Pauli1.clash (f 1 a1) (f 1 b1)
         else if g.p2 == 0 then Pauli1.clash (f 2 a2) (f 2 b2) else Pauli1.clash (f 3 a3) (f 3 b3)) +
        (if g.p0 == 1 then Pauli1.clash (f 0 a0) (f 0 b0) else if g.p1 == 1 then Pauli1.clash (f 1 a1) (f 1 b1)
         else if g.p2 == 1 then Pauli1.clash (f 2 a2) (f 2 b2) else Pauli1.clash (f 3 a3) (f 3 b3)) +
        (if g.p0 == 2 then Pauli1.clash (f 0 a0) (f 0 b0) else if g.p1 == 2 then Pauli1.clash (f 1 a1) (f 1 b1)
         else if g.p2 == 2 then Pauli1.clash (f 2 a2) (f 2 b2) else Pauli1.clash (f 3 a3) (f 3 b3)) +
        (if g.p0 == 3 then Pauli1.clash (f 0 a0) (f 0 b0) else if g.p1 == 3 then Pauli1.clash (f 1 a1) (f 1 b1)
         else if g.p2 == 3 then Pauli1.clash (f 2 a2) (f 2 b2) else Pauli1.clash (f 3 a3) (f 3 b3)) := by
      simp only [applySym4Word, clashCount]
      rw [hbin_atD Pauli1.clash 0, hbin_atD Pauli1.clash 1, hbin_atD Pauli1.clash 2, hbin_atD Pauli1.clash 3]
      simp only [f]; omega
    rw [hsplit, hval, hf_cl 0, hf_cl 1, hf_cl 2, hf_cl 3]
    simp only [clashCount]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [applySym4Word, xorWord]
    have e0 := hf_xor 0 a0 b0; have e1 := hf_xor 1 a1 b1
    have e2 := hf_xor 2 a2 b2; have e3 := hf_xor 3 a3 b3
    simp only [f] at e0 e1 e2 e3
    rw [hbin_atD Pauli1.xor 0, hbin_atD Pauli1.xor 1, hbin_atD Pauli1.xor 2, hbin_atD Pauli1.xor 3]
    rw [e0, e1, e2, e3]
  · simp only [commuteWord, hcl_eq]
  · intro hcomm
    have hcl_ev : clashCount [a0, a1, a2, a3] [b0, b1, b2, b3] % 2 = 0 := by
      simp [commuteWord] at hcomm; exact hcomm
    have hval := hperm (Pauli1.phase (f 0 a0) (f 0 b0)) (Pauli1.phase (f 1 a1) (f 1 b1))
      (Pauli1.phase (f 2 a2) (f 2 b2)) (Pauli1.phase (f 3 a3) (f 3 b3))
    have hpsplit : phaseSum (applySym4Word g [a0, a1, a2, a3]) (applySym4Word g [b0, b1, b2, b3]) =
        (if g.p0 == 0 then Pauli1.phase (f 0 a0) (f 0 b0) else if g.p1 == 0 then Pauli1.phase (f 1 a1) (f 1 b1)
         else if g.p2 == 0 then Pauli1.phase (f 2 a2) (f 2 b2) else Pauli1.phase (f 3 a3) (f 3 b3)) +
        (if g.p0 == 1 then Pauli1.phase (f 0 a0) (f 0 b0) else if g.p1 == 1 then Pauli1.phase (f 1 a1) (f 1 b1)
         else if g.p2 == 1 then Pauli1.phase (f 2 a2) (f 2 b2) else Pauli1.phase (f 3 a3) (f 3 b3)) +
        (if g.p0 == 2 then Pauli1.phase (f 0 a0) (f 0 b0) else if g.p1 == 2 then Pauli1.phase (f 1 a1) (f 1 b1)
         else if g.p2 == 2 then Pauli1.phase (f 2 a2) (f 2 b2) else Pauli1.phase (f 3 a3) (f 3 b3)) +
        (if g.p0 == 3 then Pauli1.phase (f 0 a0) (f 0 b0) else if g.p1 == 3 then Pauli1.phase (f 1 a1) (f 1 b1)
         else if g.p2 == 3 then Pauli1.phase (f 2 a2) (f 2 b2) else Pauli1.phase (f 3 a3) (f 3 b3)) := by
      simp only [applySym4Word, phaseSum]
      rw [hbin_atD Pauli1.phase 0, hbin_atD Pauli1.phase 1, hbin_atD Pauli1.phase 2, hbin_atD Pauli1.phase 3]
      simp only [f]; omega
    have p0 := hf_ph 0 a0 b0; have p1 := hf_ph 1 a1 b1
    have p2 := hf_ph 2 a2 b2; have p3 := hf_ph 3 a3 b3
    simp only [tripleNeg, hpsplit, hval]
    simp only [clashCount, phaseSum] at hcl_ev ⊢
    cases hxy : g.doXY <;> simp only [hxy, ↓reduceIte, Bool.false_eq_true] at p0 p1 p2 p3
    · have : (Pauli1.phase (f 0 a0) (f 0 b0) + Pauli1.phase (f 1 a1) (f 1 b1) +
          Pauli1.phase (f 2 a2) (f 2 b2) + Pauli1.phase (f 3 a3) (f 3 b3)) % 4 =
          (Pauli1.phase a0 b0 + (Pauli1.phase a1 b1 + (Pauli1.phase a2 b2 + (Pauli1.phase a3 b3 + 0)))) % 4 := by
        omega
      rw [this]
    · have : (Pauli1.phase (f 0 a0) (f 0 b0) + Pauli1.phase (f 1 a1) (f 1 b1) +
          Pauli1.phase (f 2 a2) (f 2 b2) + Pauli1.phase (f 3 a3) (f 3 b3)) % 4 =
          (Pauli1.phase a0 b0 + (Pauli1.phase a1 b1 + (Pauli1.phase a2 b2 + (Pauli1.phase a3 b3 + 0)))) % 4 := by
        omega
      rw [this]

/-- Hamming weight (number of non-`I` slots) of an 8-bit 4-qubit code. -/
@[expose] public def weight4 (u : Nat) : Nat :=
  pop4 ((u &&& 15) ||| ((u >>> 4) &&& 15))

/-- All 63 nonzero 3-qubit codes embedded into 4-qubit `encode4` (slot 0 = `I`). -/
@[expose] public def all3QCosets : List Nat :=
  (List.range 63).map fun i =>
    let k := i + 1
    (k &&& 7) ||| (((k >>> 3) &&& 7) <<< 4)

/-- Canonical ordered hyperbolic line `(a, b, c)` in `p^⊥ / ⟨p⟩` (`a < b < c`, each `< x ⊕ p`). -/
@[expose] public def canonHyperLine4 (a b p : Nat) : Nat × Nat × Nat :=
  let ra := min a (Nat.xor a p)
  let rb := min b (Nat.xor b p)
  let c0 := Nat.xor ra rb
  let rc := min c0 (Nat.xor c0 p)
  let (x, y) := if ra < rb then (ra, rb) else (rb, ra)
  if rc < x then (rc, x, y)
  else if rc < y then (x, rc, y)
  else (x, y, rc)

/-- Negativity count of a 4-qubit linear doily given symplectic basis `(g0, g1, g2, g3)`. -/
@[expose] public def linearNegCount4 (g0 g1 g2 g3 : Nat) : Nat :=
  let pt (m : Nat) : Nat :=
    let w0 := if (m &&& 1) != 0 then g0 else 0
    let w1 := if (m &&& 2) != 0 then Nat.xor w0 g1 else w0
    let w2 := if (m &&& 4) != 0 then Nat.xor w1 g2 else w1
    if (m &&& 8) != 0 then Nat.xor w2 g3 else w2
  (List.range 15).foldl (fun acc i =>
    let (a, b, _) := stdLineEndpoints i
    if negSign4 (pt a) (pt b) then acc + 1 else acc) 0

/-- Negativity count of a 4-qubit quadratic doily `(g0, g1, g2, g3, p, c)` (or linear lift when `isQuad = false`). -/
@[expose] public def twistNegCount4 (g0 g1 g2 g3 p c : Nat) (isQuad : Bool) : Nat :=
  let pt (m : Nat) : Nat :=
    let w0 := if (m &&& 1) != 0 then g0 else 0
    let w1 := if (m &&& 2) != 0 then Nat.xor w0 g1 else w0
    let w2 := if (m &&& 4) != 0 then Nat.xor w1 g2 else w1
    let w3 := if (m &&& 8) != 0 then Nat.xor w2 g3 else w2
    let bit :=
      if isQuad then qform4Bit c m
      else
        let l0 := ((c &&& 1) != 0) && ((m &&& 1) != 0)
        let l1 := ((c &&& 2) != 0) && ((m &&& 2) != 0)
        let l2 := ((c &&& 4) != 0) && ((m &&& 4) != 0)
        let l3 := ((c &&& 8) != 0) && ((m &&& 8) != 0)
        xor (xor l0 l1) (xor l2 l3)
    if bit then Nat.xor w3 p else w3
  (List.range 15).foldl (fun acc i =>
    let (a, b, _) := stdLineEndpoints i
    if negSign4 (pt a) (pt b) then acc + 1 else acc) 0

/-- Histogram `(n3, n4, n5, n6, n7, n8, n9, n10, n11, n12)` packed as a 10-element `List Nat`. -/
@[expose] public def addHist10 (h : List Nat) (n w : Nat) : List Nat :=
  if n < 3 || n > 12 then h
  else
    let idx := n - 3
    h.mapIdx fun i v => if i == idx then v + w else v

@[expose] public def mergeHist10 (a b : List Nat) : List Nat :=
  List.zipWith (· + ·) a b

@[expose] public def scaleHist10 (k : Nat) (a : List Nat) : List Nat :=
  a.map (· * k)

/-- Exact 3-qubit linear doily census (`336` linear doilies inside `W(5,2)`). -/
@[expose] public def census3QLinear : List Nat :=
  let pts := all3QCosets
  pts.foldl (fun acc a =>
    pts.foldl (fun acc2 b =>
      if a < b && !comm4 a b then
        let c := Nat.xor a b
        if b < c then
          let D := pts.filter fun x => comm4 x a && comm4 x b
          let g0 := D.getD 0 0
          let g1 := (D.filter fun x => !comm4 g0 x).getD 0 0
          let perp := D.filter fun x => comm4 g0 x && comm4 g1 x
          let g2 := perp.getD 0 0
          let g3 := (perp.filter fun x => !comm4 g2 x).getD 0 0
          addHist10 acc2 (linearNegCount4 g0 g1 g2 g3) 1
        else acc2
      else acc2) acc) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact 3-qubit quadratic doily census for pole `p` (`16` quadratic twists of `p^⊥ / ⟨p⟩ ≅ W(3,2)`). -/
@[expose] public def census3QQuadPole (p : Nat) : List Nat :=
  let pts := all3QCosets.filter fun x => x != p && comm4 x p && x < Nat.xor x p
  let g0 := pts.getD 0 0
  let g1 := (pts.filter fun x => !comm4 g0 x).getD 0 0
  let perp := pts.filter fun x => comm4 g0 x && comm4 g1 x
  let g2 := perp.getD 0 0
  let g3 := (perp.filter fun x => !comm4 g2 x).getD 0 0
  (List.range 16).foldl (fun acc c => addHist10 acc (twistNegCount4 g0 g1 g2 g3 p c true) 1)
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact exhaustive 3-qubit quadratic doily census (`1,008 = (9 + 27 + 27) × 16`). -/
@[expose] public def census3QQuadratic : List Nat :=
  mergeHist10 (scaleHist10 9 (census3QQuadPole 16))
    (mergeHist10 (scaleHist10 27 (census3QQuadPole 48))
      (scaleHist10 27 (census3QQuadPole 112)))

/-- Insert `key` into bucket `b ∈ 0..15` of a 16-bucket list (depth ≤ 16). -/
@[expose] public def insertBucket16 (bs : List (List Nat)) (b key : Nat) : List (List Nat) :=
  bs.mapIdx fun i xs => if i == b then key :: xs else xs

/-- Verify that a pole's stabilizer elements are valid `Sym4` fixing `p`, that every orbit's basis
    is a valid symplectic 4-basis orthogonal to `H` and commuting with `p`, and that the union of
    orbit images consists of `336` pairwise-distinct valid hyperbolic lines in `p^⊥ / ⟨p⟩`
    (single-pass 16-bucket uniqueness check: only `336` group applications per pole!). -/
@[expose] public def checkPoleOrbits (p : Nat) (elems : List Sym4) (orbs : List Orbit4) : Bool :=
  let elemsOk := elems.all fun g => g.isValidPerm && applySym4Code g p == p
  let basesOk := orbs.all fun o =>
    comm4 o.g0 p && comm4 o.g1 p && comm4 o.g2 p && comm4 o.g3 p &&
    !comm4 o.g0 o.g1 && !comm4 o.g2 o.g3 &&
    comm4 o.g0 o.g2 && comm4 o.g0 o.g3 && comm4 o.g1 o.g2 && comm4 o.g1 o.g3 &&
    comm4 o.h0 p && comm4 o.h1 p && !comm4 o.h0 o.h1 &&
    canonHyperLine4 o.h0 o.h1 p == (o.h0, o.h1, o.h2) &&
    comm4 o.g0 o.h0 && comm4 o.g0 o.h1 && comm4 o.g1 o.h0 && comm4 o.g1 o.h1 &&
    comm4 o.g2 o.h0 && comm4 o.g2 o.h1 && comm4 o.g3 o.h0 && comm4 o.g3 o.h1
  let totalImgs : Nat := orbs.foldl (fun acc o => acc + o.gIdxs.length) 0
  let empty16 : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
  let buckets := orbs.foldl (fun bs o =>
    o.gIdxs.foldl (fun bs2 gi =>
      let g := elems.getD gi ⟨0, 1, 2, 3, 0, 0, 0, 0, false⟩
      let a2 := applySym4Code g o.h0
      let b2 := applySym4Code g o.h1
      let (x, y, z) := canonHyperLine4 a2 b2 p
      insertBucket16 bs2 (x >>> 4) ((x <<< 16) ||| (y <<< 8) ||| z)) bs) empty16
  let rec noDup : List Nat → Bool
    | [] => true
    | x :: xs => !(xs.contains x) && noDup xs
  elemsOk && basesOk && (totalImgs == 336) && buckets.all noDup

/-- Fast single-orbit coboundary evaluator: computes the 15 linear line signs and 15 pole-sign
    bits ONCE per orbit (instead of 32×), then folds all 16 twists via pure `Bool` XORs! -/
@[expose] public def orbitTwistHist4 (g0 g1 g2 g3 p sz : Nat) (isQuad : Bool) : List Nat :=
  let pt1  := g0
  let pt2  := g1
  let pt3  := Nat.xor g0 g1
  let pt4  := g2
  let pt5  := Nat.xor g0 g2
  let pt6  := Nat.xor g1 g2
  let pt7  := Nat.xor pt3 g2
  let pt8  := g3
  let pt9  := Nat.xor g0 g3
  let pt10 := Nat.xor g1 g3
  let pt11 := Nat.xor pt3 g3
  let pt12 := Nat.xor g2 g3
  let pt13 := Nat.xor pt5 g3
  let pt14 := Nat.xor pt6 g3
  let pt15 := Nat.xor pt7 g3
  let l0  := negSign4 pt1 pt4;   let l1  := negSign4 pt1 pt8;   let l2  := negSign4 pt1 pt12
  let l3  := negSign4 pt2 pt4;   let l4  := negSign4 pt2 pt8;   let l5  := negSign4 pt2 pt12
  let l6  := negSign4 pt3 pt4;   let l7  := negSign4 pt3 pt8;   let l8  := negSign4 pt3 pt12
  let l9  := negSign4 pt5 pt10;  let l10 := negSign4 pt5 pt11;  let l11 := negSign4 pt6 pt9
  let l12 := negSign4 pt6 pt11;  let l13 := negSign4 pt7 pt9;   let l14 := negSign4 pt7 pt10
  let s1  := negSign4 pt1 p;     let s2  := negSign4 pt2 p;     let s3  := negSign4 pt3 p
  let s4  := negSign4 pt4 p;     let s5  := negSign4 pt5 p;     let s6  := negSign4 pt6 p
  let s7  := negSign4 pt7 p;     let s8  := negSign4 pt8 p;     let s9  := negSign4 pt9 p
  let s10 := negSign4 pt10 p;    let s11 := negSign4 pt11 p;    let s12 := negSign4 pt12 p
  let s13 := negSign4 pt13 p;    let s14 := negSign4 pt14 p;    let s15 := negSign4 pt15 p
  let fbit (c m : Nat) : Bool :=
    if isQuad then qform4Bit c m
    else
      let b0 := ((c &&& 1) != 0) && ((m &&& 1) != 0)
      let b1 := ((c &&& 2) != 0) && ((m &&& 2) != 0)
      let b2 := ((c &&& 4) != 0) && ((m &&& 4) != 0)
      let b3 := ((c &&& 8) != 0) && ((m &&& 8) != 0)
      xor (xor b0 b1) (xor b2 b3)
  (List.range 16).foldl (fun acc c =>
    let t1  := fbit c 1 && s1;   let t2  := fbit c 2 && s2;   let t3  := fbit c 3 && s3
    let t4  := fbit c 4 && s4;   let t5  := fbit c 5 && s5;   let t6  := fbit c 6 && s6
    let t7  := fbit c 7 && s7;   let t8  := fbit c 8 && s8;   let t9  := fbit c 9 && s9
    let t10 := fbit c 10 && s10; let t11 := fbit c 11 && s11; let t12 := fbit c 12 && s12
    let t13 := fbit c 13 && s13; let t14 := fbit c 14 && s14; let t15 := fbit c 15 && s15
    let cnt :=
      (if xor l0  (xor (xor t1 t4)  t5)  then 1 else 0) +
      (if xor l1  (xor (xor t1 t8)  t9)  then 1 else 0) +
      (if xor l2  (xor (xor t1 t12) t13) then 1 else 0) +
      (if xor l3  (xor (xor t2 t4)  t6)  then 1 else 0) +
      (if xor l4  (xor (xor t2 t8)  t10) then 1 else 0) +
      (if xor l5  (xor (xor t2 t12) t14) then 1 else 0) +
      (if xor l6  (xor (xor t3 t4)  t7)  then 1 else 0) +
      (if xor l7  (xor (xor t3 t8)  t11) then 1 else 0) +
      (if xor l8  (xor (xor t3 t12) t15) then 1 else 0) +
      (if xor l9  (xor (xor t5 t10) t15) then 1 else 0) +
      (if xor l10 (xor (xor t5 t11) t14) then 1 else 0) +
      (if xor l11 (xor (xor t6 t9)  t15) then 1 else 0) +
      (if xor l12 (xor (xor t6 t11) t13) then 1 else 0) +
      (if xor l13 (xor (xor t7 t9)  t14) then 1 else 0) +
      (if xor l14 (xor (xor t7 t10) t13) then 1 else 0)
    addHist10 acc cnt sz) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Weighted histogram over all `336 × 16 = 5,376` quadratic (or linear-lift) doilies for pole `p`. -/
@[expose] public def poleHist4 (p : Nat) (orbs : List Orbit4) (isQuad : Bool) : List Nat :=
  orbs.foldl (fun acc o =>
    mergeHist10 acc (orbitTwistHist4 o.g0 o.g1 o.g2 o.g3 p o.gIdxs.length isQuad))
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact exhaustive 4-qubit quadratic doily census (`1,370,880 = 255 × 336 × 16` doilies). -/
@[expose] public def census4QQuadratic : List Nat :=
  let h1 := scaleHist10 (12 * 16) census3QLinear
  let h2 := scaleHist10 54  (poleHist4 48  orbits_IIZZ true)
  let h3 := scaleHist10 108 (poleHist4 112 orbits_IZZZ true)
  let h4 := scaleHist10 81  (poleHist4 240 orbits_ZZZZ true)
  mergeHist10 h1 (mergeHist10 h2 (mergeHist10 h3 h4))

/-- Exact exhaustive 4-qubit linear doily census (`91,392 × 15`) via the exact 15-to-1 double cover. -/
@[expose] public def census4QLinearTimes15 : List Nat :=
  let h1 := scaleHist10 (12 * 16) census3QLinear
  let h2 := scaleHist10 54  (poleHist4 48  orbits_IIZZ false)
  let h3 := scaleHist10 108 (poleHist4 112 orbits_IZZZ false)
  let h4 := scaleHist10 81  (poleHist4 240 orbits_ZZZZ false)
  mergeHist10 h1 (mergeHist10 h2 (mergeHist10 h3 h4))

private theorem t6d_3q_lin : census3QLinear = [147, 0, 162, 0, 27, 0, 0, 0, 0, 0] := by decide +kernel
private theorem t6d_3q_quad : census3QQuadratic = [333, 324, 162, 108, 81, 0, 0, 0, 0, 0] := by decide +kernel
private theorem t6d_weights :
    count255 (fun u => weight4 u == 1) = 12 ∧
    count255 (fun u => weight4 u == 2) = 54 ∧
    count255 (fun u => weight4 u == 3) = 108 ∧
    count255 (fun u => weight4 u == 4) = 81 ∧
    all256 (fun u => !comm4 u 16 || !negSign4 u 16) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem t6d_orb_IIZZ : checkPoleOrbits 48  stabElems_IIZZ orbits_IIZZ = true := by decide +kernel
private theorem t6d_orb_IZZZ : checkPoleOrbits 112 stabElems_IZZZ orbits_IZZZ = true := by decide +kernel
private theorem t6d_orb_ZZZZ : checkPoleOrbits 240 stabElems_ZZZZ orbits_ZZZZ = true := by decide +kernel
private theorem t6d_hist_l2 : poleHist4 48  orbits_IIZZ false = [1410, 0, 1896, 0, 1980, 0, 72, 0, 18, 0] := by decide +kernel
private theorem t6d_hist_l3 : poleHist4 112 orbits_IZZZ false = [1218, 0, 2040, 0, 1884, 0, 216, 0, 18, 0] := by decide +kernel
private theorem t6d_hist_l4 : poleHist4 240 orbits_ZZZZ false = [1272, 0, 1872, 0, 2064, 0, 144, 0, 24, 0] := by decide +kernel
private theorem t6d_hist_q2 : poleHist4 48  orbits_IIZZ true = [730, 1680, 432, 1088, 900, 432, 96, 0, 18, 0] := by decide +kernel
private theorem t6d_hist_q3 : poleHist4 112 orbits_IZZZ true = [660, 1344, 996, 768, 828, 576, 204, 0, 0, 0] := by decide +kernel
private theorem t6d_hist_q4 : poleHist4 240 orbits_ZZZZ true = [880, 960, 1152, 512, 1200, 576, 96, 0, 0, 0] := by decide +kernel

/-- `QCB-006` (T6d): **Exhaustive 3-Qubit & 4-Qubit Doily Censuses and 4-Qubit `{10, 12}` Lacunary Gap.** -/
public theorem t6d_three_and_four_qubit_exhaustive_census_and_lacunary_gap :
    census3QLinear = [147, 0, 162, 0, 27, 0, 0, 0, 0, 0] ∧
    census3QQuadratic = [333, 324, 162, 108, 81, 0, 0, 0, 0, 0] ∧
    count255 (fun u => weight4 u == 1) = 12 ∧
    count255 (fun u => weight4 u == 2) = 54 ∧
    count255 (fun u => weight4 u == 3) = 108 ∧
    count255 (fun u => weight4 u == 4) = 81 ∧
    all256 (fun u => !comm4 u 16 || !negSign4 u 16) = true ∧
    checkPoleOrbits 48  stabElems_IIZZ orbits_IIZZ = true ∧
    checkPoleOrbits 112 stabElems_IZZZ orbits_IZZZ = true ∧
    checkPoleOrbits 240 stabElems_ZZZZ orbits_ZZZZ = true ∧
    census4QLinearTimes15 = scaleHist10 15 [22596, 0, 33696, 0, 32184, 0, 2592, 0, 324, 0] ∧
    census4QQuadratic = [210204, 313632, 255312, 183168, 240408, 132192, 34992, 0, 972, 0] ∧
    census4QQuadratic.foldl (· + ·) 0 = 1370880 := by
  have h4l : census4QLinearTimes15 = scaleHist10 15 [22596, 0, 33696, 0, 32184, 0, 2592, 0, 324, 0] := by
    simp only [census4QLinearTimes15, t6d_3q_lin, t6d_hist_l2, t6d_hist_l3, t6d_hist_l4]; decide
  have h4q : census4QQuadratic = [210204, 313632, 255312, 183168, 240408, 132192, 34992, 0, 972, 0] := by
    simp only [census4QQuadratic, t6d_3q_lin, t6d_hist_q2, t6d_hist_q3, t6d_hist_q4]; decide
  have hsum : census4QQuadratic.foldl (· + ·) 0 = 1370880 := by rw [h4q]; decide
  exact ⟨t6d_3q_lin, t6d_3q_quad, t6d_weights.1, t6d_weights.2.1, t6d_weights.2.2.1,
    t6d_weights.2.2.2.1, t6d_weights.2.2.2.2, t6d_orb_IIZZ, t6d_orb_IZZZ, t6d_orb_ZZZZ,
    h4l, h4q, hsum⟩

end PauliDoilyBridge.UniversalDoilies
