module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Explicit Matrix Pauli Algebra (`PauliDoilyBridge.PauliAlgebra`) — Challenge `QCB-001`

Zero-Mathlib, zero-`Classical.choice` formalization of single-qubit Pauli matrices
`I, X, Z, Y` over exact Gaussian integers `ℤ[i]`, proving the 2-bit symplectic encoding
`I↦0, X↦1, Z↦2, Y↦3`, exact phase rules, involution, commutation criterion, and
multi-qubit signed triple-product laws directly from explicit 2×2 matrix multiplication.
-/

namespace PauliDoilyBridge.PauliAlgebra

/-- Exact Gaussian integer `re + im * i` over `ℤ`. -/
public structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

@[expose] public def zero : GInt := ⟨0, 0⟩
@[expose] public def one : GInt := ⟨1, 0⟩
@[expose] public def negOne : GInt := ⟨-1, 0⟩
@[expose] public def imagI : GInt := ⟨0, 1⟩
@[expose] public def negI : GInt := ⟨0, -1⟩

@[expose] public def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
@[expose] public def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

public instance : Add GInt := ⟨GInt.add⟩
public instance : Mul GInt := ⟨GInt.mul⟩

/-- Exact power `i^(k mod 4)` in `ℤ[i]`. -/
@[expose] public def iPow (k : Nat) : GInt :=
  match k % 4 with
  | 0 => one
  | 1 => imagI
  | 2 => negOne
  | _ => negI

end GInt

/-- Explicit 2×2 matrix over `ℤ[i]`. -/
public structure Mat2 where
  a00 : GInt
  a01 : GInt
  a10 : GInt
  a11 : GInt
  deriving DecidableEq, Repr

namespace Mat2

@[expose] public def mul (A B : Mat2) : Mat2 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

@[expose] public def smul (c : GInt) (A : Mat2) : Mat2 :=
  { a00 := c * A.a00, a01 := c * A.a01, a10 := c * A.a10, a11 := c * A.a11 }

public instance : Mul Mat2 := ⟨Mat2.mul⟩

end Mat2

/-- Single-qubit Pauli alphabet matching the canonical symplectic bit order `I=0, X=1, Z=2, Y=3`. -/
public inductive Pauli1 where
  | I | X | Z | Y
  deriving DecidableEq, Repr

namespace Pauli1

@[expose] public def all : List Pauli1 := [.I, .X, .Z, .Y]

/-- 2-bit symplectic code: bit 0 = X-component, bit 1 = Z-component. -/
@[expose] public def toCode : Pauli1 → Nat
  | .I => 0
  | .X => 1
  | .Z => 2
  | .Y => 3

@[expose] public def ofCode (c : Nat) : Pauli1 :=
  match c % 4 with
  | 0 => .I
  | 1 => .X
  | 2 => .Z
  | _ => .Y

/-- Explicit 2×2 Hermitian Pauli matrices over `ℤ[i]`. -/
@[expose] public def mat : Pauli1 → Mat2
  | .I => ⟨GInt.one, GInt.zero, GInt.zero, GInt.one⟩
  | .X => ⟨GInt.zero, GInt.one, GInt.one, GInt.zero⟩
  | .Z => ⟨GInt.one, GInt.zero, GInt.zero, GInt.negOne⟩
  | .Y => ⟨GInt.zero, GInt.negI, GInt.imagI, GInt.zero⟩

/-- Slotwise XOR product `p ⊕ q` in the symplectic encoding. -/
@[expose] public def xor (p q : Pauli1) : Pauli1 :=
  ofCode (Nat.xor p.toCode q.toCode)

/-- Exponent `k ∈ {0,1,2,3}` such that `mat p * mat q = i^k • mat (xor p q)`. -/
@[expose] public def phase (p q : Pauli1) : Nat :=
  match p, q with
  | .X, .Y => 1
  | .Y, .Z => 1
  | .Z, .X => 1
  | .Y, .X => 3
  | .Z, .Y => 3
  | .X, .Z => 3
  | _, _   => 0

/-- Single-qubit symplectic clash indicator (`1` iff `p` and `q` anticommute). -/
@[expose] public def clash (p q : Pauli1) : Nat :=
  match p, q with
  | .I, _ | _, .I => 0
  | .X, .X | .Z, .Z | .Y, .Y => 0
  | _, _ => 1

@[expose] public def isY : Pauli1 → Nat
  | .Y => 1
  | _  => 0

/-- `QCB-001` (T1a): Explicit 2×2 matrix multiplication equals `i^(phase p q) • mat (xor p q)`. -/
public theorem t1a_pauli1_mul_law :
    ∀ p q : Pauli1, p.mat * q.mat = Mat2.smul (GInt.iPow (phase p q)) (xor p q).mat := by
  intro p q; cases p <;> cases q <;> decide

/-- `QCB-001` (T1b): Every single-qubit Pauli matrix squares to `I`. -/
public theorem t1b_pauli1_involution :
    ∀ p : Pauli1, p.mat * p.mat = Pauli1.I.mat := by
  intro p; cases p <;> decide

/-- `QCB-001` (T1c): Matrix commutation is equivalent to `clash p q = 0`. -/
public theorem t1c_pauli1_comm_iff :
    ∀ p q : Pauli1, (p.mat * q.mat = q.mat * p.mat) ↔ clash p q = 0 := by
  intro p q; cases p <;> cases q <;> decide

/-- Single-qubit phase-parity identity relating `phase p q` and `phase q p` via `clash`. -/
public theorem phase_swap_law :
    ∀ p q : Pauli1, (phase p q + phase q p) % 4 = 0 ∧
      (phase p q % 2 = clash p q) := by
  intro p q; cases p <;> cases q <;> decide

/-- Bit-formula verification: `(y_p + y_q + 2 * z_p * x_q - y_{p⊕q}) mod 4 = phase p q`. -/
public theorem phase_bit_formula :
    ∀ p q : Pauli1,
      let xp := p.toCode % 2
      let zp := p.toCode / 2
      let xq := q.toCode % 2
      let zq := q.toCode / 2
      let r := xor p q
      let xr := r.toCode % 2
      let zr := r.toCode / 2
      ((xp * zp + xq * zq + 2 * (zp * xq) + 4 - xr * zr) % 4) = phase p q := by
  intro p q; cases p <;> cases q <;> decide

end Pauli1

/-- Fixed-width `n`-qubit Pauli word represented as a `List Pauli1` of length `n`
    (leftmost element is slot 0, matching `replay.py` and `pauli-doily-v1.json`). -/
public abbrev PauliWord := List Pauli1

/-- Slotwise XOR of two Pauli words of equal length. -/
@[expose] public def xorWord : PauliWord → PauliWord → PauliWord
  | p :: ps, q :: qs => Pauli1.xor p q :: xorWord ps qs
  | _, _ => []

/-- Total symplectic clash count across slots. -/
@[expose] public def clashCount : PauliWord → PauliWord → Nat
  | p :: ps, q :: qs => Pauli1.clash p q + clashCount ps qs
  | _, _ => 0

/-- Total phase exponent `∑ phase1(p_i, q_i) mod 4`. -/
@[expose] public def phaseSum : PauliWord → PauliWord → Nat
  | p :: ps, q :: qs => Pauli1.phase p q + phaseSum ps qs
  | _, _ => 0

/-- Two multi-qubit Pauli words commute iff their slot clash count is even. -/
@[expose] public def commuteWord (u v : PauliWord) : Bool :=
  clashCount u v % 2 == 0

/-- Number of `Y` factors (even iff operator is real symmetric). -/
@[expose] public def yCount : PauliWord → Nat
  | [] => 0
  | p :: ps => Pauli1.isY p + yCount ps

/-- Sign bit of a commuting triple `(u, v, u ⊕ v)`: `true` iff `P_u P_v = -P_{u ⊕ v}` (`phaseSum % 4 == 2`). -/
@[expose] public def tripleNeg (u v : PauliWord) : Bool :=
  phaseSum u v % 4 == 2

public theorem clash_symm_aux : ∀ u v : PauliWord, clashCount u v = clashCount v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, q :: qs => by
      simp only [clashCount]
      have h1 : Pauli1.clash p q = Pauli1.clash q p := by cases p <;> cases q <;> rfl
      rw [h1, clash_symm_aux ps qs]

/-- `QCB-001` (T1d): Multi-qubit commutation is symmetric for all widths `n`. -/
public theorem t1d_commuteWord_symm (u v : PauliWord) :
    commuteWord u v = commuteWord v u := by
  simp only [commuteWord, clash_symm_aux u v]

public theorem phaseSum_parity_eq_clashCount :
    ∀ u v : PauliWord, phaseSum u v % 2 = clashCount u v % 2
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, q :: qs => by
      simp only [phaseSum, clashCount]
      have h1 : Pauli1.phase p q % 2 = Pauli1.clash p q % 2 := by
        cases p <;> cases q <;> rfl
      have ih := phaseSum_parity_eq_clashCount ps qs
      omega

/-- `QCB-001` (T1e): Every commuting multi-qubit pair has real product sign (`phaseSum % 2 = 0`). -/
public theorem t1e_commute_phase_real (u v : PauliWord)
    (h : commuteWord u v = true) : phaseSum u v % 2 = 0 := by
  have hc : clashCount u v % 2 = 0 := by
    simp only [commuteWord, beq_iff_eq] at h
    exact h
  rw [phaseSum_parity_eq_clashCount u v, hc]

public theorem phaseSum_swap_mod4 :
    ∀ u v : PauliWord, (phaseSum u v + phaseSum v u) % 4 = 0
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, q :: qs => by
      simp only [phaseSum]
      have h1 : (Pauli1.phase p q + Pauli1.phase q p) % 4 = 0 := by
        cases p <;> cases q <;> rfl
      have ih := phaseSum_swap_mod4 ps qs
      omega

/-- `QCB-001` (T1f): On any commuting pair `(u, v)`, `tripleNeg u v = tripleNeg v u`. -/
public theorem t1f_tripleNeg_symm (u v : PauliWord)
    (h : commuteWord u v = true) : tripleNeg u v = tripleNeg v u := by
  have hr1 : phaseSum u v % 2 = 0 := t1e_commute_phase_real u v h
  have hr2 : phaseSum v u % 2 = 0 := t1e_commute_phase_real v u (by rw [t1d_commuteWord_symm]; exact h)
  have hsum : (phaseSum u v + phaseSum v u) % 4 = 0 := phaseSum_swap_mod4 u v
  simp only [tripleNeg]
  have heq : (phaseSum u v % 4 == 2) = (phaseSum v u % 4 == 2) := by
    have : phaseSum u v % 4 = phaseSum v u % 4 := by omega
    rw [this]
  exact heq

end PauliDoilyBridge.PauliAlgebra
