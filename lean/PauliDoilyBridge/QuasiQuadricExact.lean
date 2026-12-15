module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.SanigaGeometries
public import PauliDoilyBridge.NonadS10Decad
public import PauliDoilyBridge.QuasiQuadricExactData

/-!
# Exact Four-Qubit Quasi-Quadric Contextuality Degrees (`QuasiQuadricExact`) — Challenge `QCB-010`

Zero-Mathlib, zero-`Classical.choice`, zero-`native_decide`, zero-`set_option maxRecDepth`
pure-kernel formalization closing all four open four-qubit quasi-quadric residual brackets
via carry-free base-`2^20` `GF(2)` negative-parity-circuit packing duality:

- `t10a_parity_circuit_packing_soundness_and_k95_exact_55`:
  Proves general `GF(2)` negative-parity-circuit packing soundness
  `parity_circuit_packing_lower_bound` for ANY 4-qubit Pauli configuration `mask` and ANY
  `±1` assignment `f : Nat → Bool`, and closes `K_95 = S_B ∩ Q⁺(7,2)` (`95` pts, `635` lines)
  to exact contextuality degree `55` (`D = 100`, `sumW = 5423 > 5400`, `150` circuits).
- `t10b_k103_exact_107`:
  Closes `K_103 = K_95 ∪ red_8(XIXX)` (`103` pts, `759` lines) to exact contextuality degree `107`
  (`D = 240`, `sumW = 25441 > 25440`, `478` circuits).
- `t10c_sb4flip_exact_123_beats_floor_by_64`:
  Closes the unique minimum-context 4-fiber flip `S_B^(4)` (`135` pts, `1063` lines, spectral
  floor `59`) to exact contextuality degree `123` (`D = 360`, `sumW = 44010 > 43920`, `517`
  circuits; exceeding its universal spectral floor `59` by `+64` contexts).
- `t10d_sb_aug_exact_127_and_qq_digest`:
  Closes Metod Saniga's augmented quasi-quadric `S_B^+ = S_B ∪ red_8(XIXX)` (`143` pts, `1219`
  lines, floor `95`) to exact contextuality degree `127` (`D = 240`, `sumW = 30254 > 30240`,
  `462` circuits), and certifies the canonical `QCB-010` 64-bit FNV-1a cross-language parity
  digest `0x6dd2e4a1bc9d39bd` across Lean 4, Safe Rust, ISO C11, and Python.

Strictly within `[propext, Quot.sound]` (ZERO `Classical.choice`).
-/

namespace PauliDoilyBridge.QuasiQuadricExact

open PauliDoilyBridge.SanigaGeometries
open PauliDoilyBridge.NonadS10Decad
open PauliDoilyBridge.QuasiQuadricExactData

/-! ### Part 1. Pure-`Nat` Four-Qubit Configuration Geometry & Violation Counter -/

/-- Exact bit test via C++ kernel `Nat.div` / `Nat.mod`. -/
@[expose] public def bitAt (m k : Nat) : Bool := (m / 2 ^ k) % 2 == 1

/-- Fast pure-`Nat` 4-qubit commutation predicate using only `Nat.div` / `Nat.mod` / `pop4F`. -/
@[expose] public def comm4F (u v : Nat) : Bool :=
  let ux := u % 16; let uz := u / 16
  let vx := v % 16; let vz := v / 16
  ((pop4F (ux &&& vz) + pop4F (uz &&& vx)) % 2) == 0

@[expose] public def cfgPointsGo (mask : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc =>
    let cur := k + 1
    cfgPointsGo mask k (if bitAt mask cur then cur :: acc else acc)

/-- Strictly ascending list of nonzero observables (`1..255`) in a 256-bit configuration mask. -/
@[expose] public def cfgPoints (mask : Nat) : List Nat :=
  cfgPointsGo mask 255 []

/-- Count nonzero observables (`1..255`) in a 256-bit configuration mask. -/
@[expose] public def cfgPointCount (mask : Nat) : Nat :=
  (cfgPoints mask).length

@[expose] public def cfgLinesForU (mask u : Nat) : List Nat → List Nat
  | [] => []
  | v :: rest =>
    if comm4F u v then
      let w := Nat.xor u v
      if v < w && w < 256 && bitAt mask w then
        (u * 256 + v) :: cfgLinesForU mask u rest
      else
        cfgLinesForU mask u rest
    else
      cfgLinesForU mask u rest

@[expose] public def cfgLinesOfPts (mask : Nat) : List Nat → List Nat
  | [] => []
  | u :: rest => cfgLinesForU mask u rest ++ cfgLinesOfPts mask rest

/-- Canonical strictly-sorted list of all commuting context codes `256 * u + v` (`0 < u < v < u ⊕ v < 256`)
    contained in the 4-qubit observable mask `mask`. -/
@[expose] public def cfgLines (mask : Nat) : List Nat :=
  cfgLinesOfPts mask (cfgPoints mask)

/-- Whether a `±1` assignment `f : Nat → Bool` (`true = -1`, `false = +1`) violates canonical line `code`. -/
@[expose] public def lineViolated (code : Nat) (f : Nat → Bool) : Bool :=
  let u := code / 256
  let v := code % 256
  let w := Nat.xor u v
  xor (xor (f u) (f v)) (f w) != negSign4F u v

/-- Exact number of lines in `lines` violated by `f : Nat → Bool`. -/
@[expose] public def linesViolCount (lines : List Nat) (f : Nat → Bool) : Nat :=
  lines.foldl (fun acc code => if lineViolated code f then acc + 1 else acc) 0

/-- Exact number of commuting contexts of configuration `mask` violated by `f : Nat → Bool`. -/
@[expose] public def cfgViolCount (mask : Nat) (f : Nat → Bool) : Nat :=
  linesViolCount (cfgLines mask) f

/-! ### Part 2. O(log N) Indexed Line Table & 256-Bit Point-Parity Accumulator -/

/-- Complete binary tree for `O(log N)` pure-kernel array lookups (`depth 5` / `depth 6`). -/
public inductive Tree2 (α : Type) where
  | leaf (v : α)
  | node (l r : Tree2 α)

namespace Tree2

/-- Construct a constant complete binary tree of depth `d`. -/
@[expose] public def mkConst {α : Type} (v : α) : Nat → Tree2 α
  | 0 => .leaf v
  | d + 1 => let sub := mkConst v d; .node sub sub

/-- Look up index `k` (LSB-first bit routing). -/
@[expose] public def get {α : Type} : Tree2 α → Nat → α
  | .leaf v, _ => v
  | .node l r, k => if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)

/-- Update index `k` (LSB-first bit routing). -/
@[expose] public def set {α : Type} (val : α) : Tree2 α → Nat → Tree2 α
  | .leaf _, _ => .leaf val
  | .node l r, k => if k % 2 == 0 then .node (l.set val (k / 2)) r else .node l (r.set val (k / 2))

/-- Exact depth predicate. -/
public def HasDepth {α : Type} : Tree2 α → Nat → Prop
  | .leaf _, 0 => True
  | .node l r, d + 1 => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

private theorem hasDepth_mkConst {α : Type} (v : α) (d : Nat) : (mkConst v d).HasDepth d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private theorem hasDepth_set {α : Type} {t : Tree2 α} {d : Nat} (ht : t.HasDepth d)
    (val : α) (k : Nat) : (t.set val k).HasDepth d := by
  induction d generalizing t k with
  | zero => cases t <;> simp_all [HasDepth, set]
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      simp only [set]
      split
      · exact ⟨ih ht.1 _, ht.2⟩
      · exact ⟨ht.1, ih ht.2 _⟩

private theorem get_set {α : Type} {t : Tree2 α} {d : Nat} (ht : t.HasDepth d)
    (val : α) {k j : Nat} (hk : k < 2 ^ d) (hj : j < 2 ^ d) :
    (t.set val k).get j = if k = j then val else t.get j := by
  induction d generalizing t k j with
  | zero =>
    cases t with
    | leaf v =>
      have hk0 : k = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hk0; subst hj0; rfl
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      have hk2 : k / 2 < 2 ^ d := by omega
      have hj2 : j / 2 < 2 ^ d := by omega
      simp only [set]
      rcases Decidable.em (k % 2 = 0) with hkm | hkm <;> rcases Decidable.em (j % 2 = 0) with hjm | hjm
      · simp only [hkm, hjm, beq_self_eq_true, ↓reduceIte, get]
        rw [ih ht.1 hk2 hj2]
        have hiff : k / 2 = j / 2 ↔ k = j :=
          ⟨fun h => by omega, fun h => by omega⟩
        rcases Decidable.em (k = j) with h | h
        · simp only [h, ↓reduceIte]
        · have hne2 : k / 2 ≠ j / 2 := fun h' => h (hiff.mp h')
          simp only [hne2, h, ↓reduceIte]
      · have hne : k ≠ j := by omega
        have hjb : (j % 2 == 0) = false := beq_false_of_ne hjm
        simp only [hkm, beq_self_eq_true, ↓reduceIte, get, hjb, Bool.false_eq_true, hne]
      · have hne : k ≠ j := by omega
        have hkb : (k % 2 == 0) = false := beq_false_of_ne hkm
        simp only [hkb, Bool.false_eq_true, ↓reduceIte, get, hjm, beq_self_eq_true, hne]
      · have hkb : (k % 2 == 0) = false := beq_false_of_ne hkm
        have hjb : (j % 2 == 0) = false := beq_false_of_ne hjm
        simp only [hkb, hjb, Bool.false_eq_true, ↓reduceIte, get]
        rw [ih ht.2 hk2 hj2]
        have hiff : k / 2 = j / 2 ↔ k = j :=
          ⟨fun h => by omega, fun h => by omega⟩
        rcases Decidable.em (k = j) with h | h
        · simp only [h, ↓reduceIte]
        · have hne2 : k / 2 ≠ j / 2 := fun h' => h (hiff.mp h')
          simp only [hne2, h, ↓reduceIte]

end Tree2

/-- 256-bit XOR parity accumulator split into 8 × 32-bit `Nat` words. -/
public structure Par8 where
  /-- Bits `0..31`. -/
  w0 : Nat
  /-- Bits `32..63`. -/
  w1 : Nat
  /-- Bits `64..95`. -/
  w2 : Nat
  /-- Bits `96..127`. -/
  w3 : Nat
  /-- Bits `128..159`. -/
  w4 : Nat
  /-- Bits `160..191`. -/
  w5 : Nat
  /-- Bits `192..223`. -/
  w6 : Nat
  /-- Bits `224..255`. -/
  w7 : Nat

namespace Par8

/-- Zero parity mask. -/
@[expose] public def zero : Par8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Single-bit mask for observable `p ∈ 0..255`. -/
@[expose] public def ofPoint (p : Nat) : Par8 :=
  let bit := 2 ^ (p % 32)
  match p / 32 with
  | 0 => ⟨bit, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, bit, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, bit, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, bit, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, bit, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, bit, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, bit, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, bit⟩

/-- Componentwise XOR. -/
@[expose] public def xor (a b : Par8) : Par8 :=
  ⟨Nat.xor a.w0 b.w0, Nat.xor a.w1 b.w1, Nat.xor a.w2 b.w2, Nat.xor a.w3 b.w3,
   Nat.xor a.w4 b.w4, Nat.xor a.w5 b.w5, Nat.xor a.w6 b.w6, Nat.xor a.w7 b.w7⟩

/-- Triple observable parity mask `{u, v, u ⊕ v}`. -/
@[expose] public def ofTriple (u v w : Nat) : Par8 :=
  (ofPoint u).xor ((ofPoint v).xor (ofPoint w))

/-- Check all 256 parity bits are zero. -/
@[expose] public def isZero (a : Par8) : Bool :=
  a.w0 == 0 && a.w1 == 0 && a.w2 == 0 && a.w3 == 0 &&
  a.w4 == 0 && a.w5 == 0 && a.w6 == 0 && a.w7 == 0

private def evalWord (w : Nat) (base : Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => Bool.xor (evalWord w base f k) (if w.testBit k then f (base + k) else false)

private def eval (p : Par8) (f : Nat → Bool) : Bool :=
  Bool.xor (evalWord p.w0 0 f 32)
  (Bool.xor (evalWord p.w1 32 f 32)
  (Bool.xor (evalWord p.w2 64 f 32)
  (Bool.xor (evalWord p.w3 96 f 32)
  (Bool.xor (evalWord p.w4 128 f 32)
  (Bool.xor (evalWord p.w5 160 f 32)
  (Bool.xor (evalWord p.w6 192 f 32)
            (evalWord p.w7 224 f 32)))))))

private theorem evalWord_zero (base : Nat) (f : Nat → Bool) (n : Nat) :
    evalWord 0 base f n = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evalWord, ih]

private theorem evalWord_xor (a b base : Nat) (f : Nat → Bool) (n : Nat) :
    evalWord (Nat.xor a b) base f n = Bool.xor (evalWord a base f n) (evalWord b base f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have htb : (Nat.xor a b).testBit n = (a.testBit n ^^ b.testBit n) := Nat.testBit_xor a b n
    simp only [evalWord, htb, ih]
    cases a.testBit n <;> cases b.testBit n <;> cases evalWord a base f n <;>
      cases evalWord b base f n <;> cases f (base + n) <;> rfl

private theorem evalWord_pow2 (r base : Nat) (f : Nat → Bool) (n : Nat) :
    evalWord (2 ^ r) base f n = if r < n then f (base + r) else false := by
  induction n with
  | zero => simp [evalWord]
  | succ n ih =>
    simp only [evalWord, Nat.testBit_two_pow, ih]
    rcases Decidable.em (r < n) with hr | hr
    · have hne : ¬ (r = n) := by omega
      have hlt : r < n + 1 := by omega
      simp [hr, hne, hlt]
    · rcases Decidable.em (r = n) with heq | heq
      · subst heq
        simp
      · have hnlt : ¬ (r < n + 1) := by omega
        simp [hr, heq, hnlt]

private theorem eval_zero (f : Nat → Bool) : eval zero f = false := by
  simp [eval, zero, evalWord_zero]

private theorem eval_of_isZero {p : Par8} (hz : p.isZero = true) (f : Nat → Bool) :
    eval p f = false := by
  simp only [isZero, Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hz
  simp [eval, h0, h1, h2, h3, h4, h5, h6, h7, evalWord_zero]

private theorem eval_xor (a b : Par8) (f : Nat → Bool) :
    eval (a.xor b) f = Bool.xor (eval a f) (eval b f) := by
  simp only [eval, xor, evalWord_xor]
  generalize evalWord a.w0 0 f 32 = a0; generalize evalWord b.w0 0 f 32 = b0
  generalize evalWord a.w1 32 f 32 = a1; generalize evalWord b.w1 32 f 32 = b1
  generalize evalWord a.w2 64 f 32 = a2; generalize evalWord b.w2 64 f 32 = b2
  generalize evalWord a.w3 96 f 32 = a3; generalize evalWord b.w3 96 f 32 = b3
  generalize evalWord a.w4 128 f 32 = a4; generalize evalWord b.w4 128 f 32 = b4
  generalize evalWord a.w5 160 f 32 = a5; generalize evalWord b.w5 160 f 32 = b5
  generalize evalWord a.w6 192 f 32 = a6; generalize evalWord b.w6 192 f 32 = b6
  generalize evalWord a.w7 224 f 32 = a7; generalize evalWord b.w7 224 f 32 = b7
  have hswap : ∀ x y z w : Bool,
      Bool.xor (Bool.xor x y) (Bool.xor z w) = Bool.xor (Bool.xor x z) (Bool.xor y w) := by
    decide
  rw [hswap a6 b6, hswap a5 b5, hswap a4 b4, hswap a3 b3, hswap a2 b2, hswap a1 b1, hswap a0 b0]

private theorem eval_ofPoint {p : Nat} (hp : p < 256) (f : Nat → Bool) :
    eval (ofPoint p) f = f p := by
  have hmod : p % 32 < 32 := Nat.mod_lt p (by decide)
  have hdiv : p / 32 < 8 := by omega
  unfold ofPoint
  match hd : p / 32 with
  | 0 => simp [eval, evalWord_zero, evalWord_pow2, hmod]; congr 1; omega
  | 1 => simp [eval, evalWord_zero, evalWord_pow2, hmod]; congr 1; omega
  | 2 => simp [eval, evalWord_zero, evalWord_pow2, hmod]; congr 1; omega
  | 3 => simp [eval, evalWord_zero, evalWord_pow2, hmod]; congr 1; omega
  | 4 => simp [eval, evalWord_zero, evalWord_pow2, hmod]; congr 1; omega
  | 5 => simp [eval, evalWord_zero, evalWord_pow2, hmod]; congr 1; omega
  | 6 => simp [eval, evalWord_zero, evalWord_pow2, hmod]; congr 1; omega
  | 7 => simp [eval, evalWord_zero, evalWord_pow2, hmod]; congr 1; omega
  | _ + 8 => omega

private theorem eval_ofTriple {u v w : Nat} (hu : u < 256) (hv : v < 256) (hw : w < 256)
    (f : Nat → Bool) :
    eval (ofTriple u v w) f = Bool.xor (Bool.xor (f u) (f v)) (f w) := by
  simp only [ofTriple, eval_xor, eval_ofPoint hu, eval_ofPoint hv, eval_ofPoint hw]
  cases f u <;> cases f v <;> cases f w <;> rfl

end Par8

/-! ### Part 3. Carry-Free Base-`2^20` Line Table & Packing Checker -/

/-- Precomputed metadata for one canonical line in the 2-level lookup tree. -/
public structure LineInfo where
  /-- Canonical line code `256 * u + v`. -/
  code : Nat
  /-- 256-bit point-parity mask `{u, v, u ⊕ v}`. -/
  tri : Par8
  /-- Negative operator-product sign `negSign4F u v`. -/
  isNeg : Bool
  /-- Base-`2^20` incidence weight `2 ^ (20 * idx)`. -/
  pow20 : Nat

@[expose] public def badLine : LineInfo := ⟨0, Par8.zero, false, 0⟩

@[expose] public def mkLineInfo (idx code : Nat) : LineInfo :=
  let u := code / 256
  let v := code % 256
  let w := Nat.xor u v
  ⟨code, Par8.ofTriple u v w, negSign4F u v, 2 ^ (20 * idx)⟩

@[expose] public def getLine (t : Tree2 (Tree2 LineInfo)) (idx : Nat) : LineInfo :=
  (t.get (idx / 64)).get (idx % 64)

@[expose] public def buildChunk64Go (baseIdx : Nat) (xs : List Nat) (i : Nat) (t : Tree2 LineInfo) :
    Tree2 LineInfo :=
  match xs with
  | [] => t
  | code :: rest => buildChunk64Go baseIdx rest (i + 1) (t.set (mkLineInfo (baseIdx + i) code) i)

@[expose] public def buildLineTableGo (cs : List (List Nat)) (ci : Nat) (ok : Bool)
    (top : Tree2 (Tree2 LineInfo)) : Bool × Tree2 (Tree2 LineInfo) :=
  match cs with
  | [] => (ok, top)
  | ch :: rest =>
    let lenOk := ci < 32 && (ch.length == 64 || (rest.isEmpty && ch.length <= 64))
    let sub := buildChunk64Go (ci * 64) ch 0 (Tree2.mkConst badLine 6)
    buildLineTableGo rest (ci + 1) (ok && lenOk) (top.set sub ci)

@[expose] public def checkCircGo (numLines : Nat) (lt : Tree2 (Tree2 LineInfo)) (es : List Nat)
    (ok : Bool) (pm : Par8) (np : Bool) (im : Nat) : Bool × Nat :=
  match es with
  | [] => (ok && pm.isZero && np, im)
  | idx :: rest =>
    let info := getLine lt idx
    checkCircGo numLines lt rest (ok && decide (idx < numLines)) (pm.xor info.tri)
      (Bool.xor np info.isNeg) (im + info.pow20)

@[expose] public def checkCertChunkGo (numLines : Nat) (lt : Tree2 (Tree2 LineInfo))
    (cs : List (Nat × List Nat)) (ok : Bool) (totW totInc acc : Nat) : Bool × Nat × Nat × Nat :=
  match cs with
  | [] => (ok, totW, totInc, acc)
  | (w, es) :: rest =>
    let (cok, im) := checkCircGo numLines lt es true Par8.zero false 0
    checkCertChunkGo numLines lt rest (ok && decide (0 < w) && cok)
      (totW + w) (totInc + w * es.length) (acc + w * im)

@[expose] public def checkCertChunksGo (numLines : Nat) (lt : Tree2 (Tree2 LineInfo))
    (ccs : List (List (Nat × List Nat))) (ok : Bool) (totW totInc acc : Nat) :
    Bool × Nat × Nat × Nat :=
  match ccs with
  | [] => (ok, totW, totInc, acc)
  | ch :: rest =>
    let (cok, w1, inc1, acc1) := checkCertChunkGo numLines lt ch true 0 0 0
    checkCertChunksGo numLines lt rest (ok && cok) (totW + w1) (totInc + inc1) (acc + acc1)

/-- Check every base-`2^20` lane of `acc` is `≤ capD` (`0..numLines-1`) and no high overflow remains. -/
@[expose] public def checkLoadsCapGo (capD : Nat) : Nat → Nat → Bool → Nat → Bool × Nat
  | 0, rem, ok, mx => (ok && (rem == 0), mx)
  | n + 1, rem, ok, mx =>
    let load := rem % 1048576
    checkLoadsCapGo capD n (rem / 1048576) (ok && decide (load ≤ capD)) (if load > mx then load else mx)

/-- Pure-kernel packing checker on precomputed `lines` returning `(ok, acc, maxLoad)` where `acc`
    holds all `lines.length` exact base-`2^20` weighted line loads and `totInc < 1048576` guarantees zero lane overflow. -/
@[expose] public def runPackingCertOnLines (lines : List Nat) (capD expectedSumW : Nat)
    (lineChunks : List (List Nat)) (certChunks : List (List (Nat × List Nat))) :
    Bool × Nat × Nat :=
  let numLines := lines.length
  if !(lineChunks.flatten == lines && capD < 1048576) then (false, 0, 0)
  else
    let (tok, lt) := buildLineTableGo lineChunks 0 true (Tree2.mkConst (Tree2.mkConst badLine 6) 5)
    if !tok then (false, 0, 0)
    else
      let (cok, totW, totInc, acc) := checkCertChunksGo numLines lt certChunks true 0 0 0
      let (lok, maxLoad) := checkLoadsCapGo capD numLines acc true 0
      (cok && lok && (totW == expectedSumW) && decide (totInc < 1048576), acc, maxLoad)

/-- Pure-kernel packing checker returning `(ok, acc, maxLoad)`. -/
@[expose] public def runPackingCert (mask capD expectedSumW : Nat)
    (lineChunks : List (List Nat)) (certChunks : List (List (Nat × List Nat))) :
    Bool × Nat × Nat :=
  runPackingCertOnLines (cfgLines mask) capD expectedSumW lineChunks certChunks

/-- Boolean predicate wrapper for `runPackingCert`. -/
@[expose] public def checkPackingCert (mask capD expectedSumW : Nat)
    (lineChunks : List (List Nat)) (certChunks : List (List (Nat × List Nat))) : Bool :=
  (runPackingCert mask capD expectedSumW lineChunks certChunks).1

/-! ### Part 4. Pure-`Nat` Soundness Proof (Zero Mathlib, Zero `Classical.choice`) -/

private theorem cfgPoints_valid (mask : Nat) : ∀ u ∈ cfgPoints mask, u < 256 := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 255) (acc : List Nat) (hacc : ∀ u ∈ acc, u < 256),
      ∀ u ∈ cfgPointsGo mask k acc, u < 256 := by
    intro k
    induction k with
    | zero => intro _ acc hacc; exact hacc
    | succ k ih =>
      intro hk acc hacc
      unfold cfgPointsGo
      apply ih (by omega)
      intro u hu
      rcases Decidable.em (bitAt mask (k + 1) = true) with hb | hb
      · simp only [hb, ↓reduceIte] at hu
        cases hu with
        | head => omega
        | tail _ htl => exact hacc u htl
      · simp only [hb] at hu
        exact hacc u hu
  exact hgo 255 (Nat.le_refl 255) [] (fun _ h => nomatch h)

private theorem cfgLinesForU_valid (mask u : Nat) (hu : u < 256) (vs : List Nat)
    (hvs : ∀ v ∈ vs, v < 256) :
    ∀ c ∈ cfgLinesForU mask u vs, c / 256 < 256 ∧ c % 256 < 256 := by
  induction vs with
  | nil => intro _ h; cases h
  | cons v rest ih =>
    intro c hc
    have hv : v < 256 := hvs v (List.Mem.head rest)
    have hrest : ∀ x ∈ rest, x < 256 := fun x hx => hvs x (List.Mem.tail v hx)
    unfold cfgLinesForU at hc
    rcases Decidable.em (comm4F u v = true) with h1 | h1
    · simp only [h1, ↓reduceIte] at hc
      rcases Decidable.em ((decide (v < Nat.xor u v) && decide (Nat.xor u v < 256) && bitAt mask (Nat.xor u v)) = true) with h2 | h2
      · simp only [h2, ↓reduceIte] at hc
        cases hc with
        | head => exact ⟨by omega, by omega⟩
        | tail _ htl => exact ih hrest c htl
      · simp only [h2] at hc
        exact ih hrest c hc
    · simp only [h1] at hc
      exact ih hrest c hc

private theorem cfgLinesOfPts_valid (mask : Nat) (pts : List Nat) (hpts : ∀ u ∈ pts, u < 256) :
    ∀ c ∈ cfgLinesOfPts mask pts, c / 256 < 256 ∧ c % 256 < 256 := by
  induction pts with
  | nil => intro _ h; cases h
  | cons u rest ih =>
    intro c hc
    have hu : u < 256 := hpts u (List.Mem.head rest)
    have hrest : ∀ x ∈ rest, x < 256 := fun x hx => hpts x (List.Mem.tail u hx)
    unfold cfgLinesOfPts at hc
    rw [List.mem_append] at hc
    rcases hc with h1 | h2
    · exact cfgLinesForU_valid mask u hu rest hrest c h1
    · exact ih hrest c h2

private theorem cfgLines_valid (mask : Nat) :
    ∀ c ∈ cfgLines mask, c / 256 < 256 ∧ c % 256 < 256 :=
  cfgLinesOfPts_valid mask (cfgPoints mask) (cfgPoints_valid mask)

private theorem getElem_eq_of_list_eq {xs ys : List Nat} (h : xs = ys) {k : Nat}
    (hx : k < xs.length) (hy : k < ys.length) : xs[k]'hx = ys[k]'hy := by
  subst h; rfl

private theorem buildChunk64Go_spec (baseIdx : Nat) (xs : List Nat) (i : Nat)
    (t : Tree2 LineInfo) (ht : t.HasDepth 6) (hilen : i + xs.length ≤ 64) :
    (buildChunk64Go baseIdx xs i t).HasDepth 6 ∧
    (∀ k (hk : k < xs.length),
      (buildChunk64Go baseIdx xs i t).get (i + k) = mkLineInfo (baseIdx + (i + k)) xs[k]) ∧
    (∀ j < i, (buildChunk64Go baseIdx xs i t).get j = t.get j) := by
  induction xs generalizing i t with
  | nil => exact ⟨ht, fun k hk => by simp at hk, fun _ _ => rfl⟩
  | cons code rest ih =>
    dsimp only [buildChunk64Go]
    have hlen' : i + 1 + rest.length ≤ 64 := by simp at hilen; omega
    have hi64 : i < 2 ^ 6 := by simp at hilen; omega
    have ht' : (t.set (mkLineInfo (baseIdx + i) code) i).HasDepth 6 := Tree2.hasDepth_set ht _ _
    obtain ⟨hd, hget, hpres⟩ := ih (i + 1) _ ht' hlen'
    refine ⟨hd, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [hpres i (by omega), Tree2.get_set ht _ hi64 hi64]
        simp only [↓reduceIte]
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rw [← hidx]
        exact hget k' hk'
    · intro j hj
      have hj64 : j < 2 ^ 6 := by omega
      have hne : i ≠ j := by omega
      rw [hpres j (by omega), Tree2.get_set ht _ hi64 hj64]
      simp only [hne, ↓reduceIte]

private theorem buildLineTableGo_false (cs : List (List Nat)) (ci : Nat)
    (top : Tree2 (Tree2 LineInfo)) :
    (buildLineTableGo cs ci false top).1 = false := by
  induction cs generalizing ci top with
  | nil => rfl
  | cons _ _ ih => simp only [buildLineTableGo, Bool.false_and]; exact ih ..

private theorem buildLineTableGo_spec (cs : List (List Nat)) (ci : Nat) (ok : Bool)
    (top : Tree2 (Tree2 LineInfo)) (htop : top.HasDepth 5)
    (hres : (buildLineTableGo cs ci ok top).1 = true) :
    ok = true ∧
    (∀ k (hk : k < cs.flatten.length),
      getLine (buildLineTableGo cs ci ok top).2 (ci * 64 + k) =
        mkLineInfo (ci * 64 + k) cs.flatten[k]) ∧
    (∀ c < ci, (buildLineTableGo cs ci ok top).2.get c = top.get c) := by
  induction cs generalizing ci ok top with
  | nil =>
    dsimp only [buildLineTableGo] at hres ⊢
    exact ⟨hres, fun k hk => by simp at hk, fun _ _ => rfl⟩
  | cons ch rest ih =>
    dsimp only [buildLineTableGo] at hres ⊢
    have hstep : (ok && (decide (ci < 32) && (ch.length == 64 || (rest.isEmpty && decide (ch.length ≤ 64))))) = true := by
      cases h : (ok && (decide (ci < 32) && (ch.length == 64 || (rest.isEmpty && decide (ch.length ≤ 64)))))
      · rw [h, buildLineTableGo_false] at hres; cases hres
      · rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep
    obtain ⟨hok, hci32, hlen⟩ := hstep
    have hch_le : ch.length ≤ 64 := by
      rcases hlen with h | ⟨_, h⟩ <;> omega
    have hci_pow : ci < 2 ^ 5 := by omega
    obtain ⟨_, hsubGet, _⟩ := buildChunk64Go_spec (ci * 64) ch 0
      (Tree2.mkConst badLine 6) (Tree2.hasDepth_mkConst badLine 6) (by omega)
    have htop' : (top.set (buildChunk64Go (ci * 64) ch 0 (Tree2.mkConst badLine 6)) ci).HasDepth 5 :=
      Tree2.hasDepth_set htop _ _
    obtain ⟨_, hrestGet, hpres⟩ := ih (ci + 1) _ _ htop' hres
    refine ⟨hok, ?_, ?_⟩
    · intro k hk
      simp only [List.flatten_cons] at hk ⊢
      rcases Decidable.em (k < ch.length) with hkc | hkc
      · have hge1 : (ch ++ rest.flatten)[k] = ch[k] := List.getElem_append_left hkc
        rw [hge1]
        have hdiv : (ci * 64 + k) / 64 = ci := by omega
        have hmod : (ci * 64 + k) % 64 = k := by omega
        unfold getLine
        rw [hdiv, hmod, hpres ci (by omega), Tree2.get_set htop _ hci_pow hci_pow]
        simp only [↓reduceIte]
        simpa using hsubGet k hkc
      · rcases hlen with hch64 | ⟨hremp, _⟩
        · have hk' : k - ch.length < rest.flatten.length := by rw [List.length_append] at hk; omega
          have hge1 : (ch ++ rest.flatten)[k] = rest.flatten[k - ch.length] :=
            List.getElem_append_right (by omega)
          have hidx_eq : (ci + 1) * 64 + (k - ch.length) = ci * 64 + k := by omega
          rw [hge1, ← hidx_eq]
          exact hrestGet (k - ch.length) hk'
        · rw [List.isEmpty_iff] at hremp
          subst hremp
          simp at hk
          exact False.elim (hkc hk)
    · intro c hc
      have hc32 : c < 2 ^ 5 := by omega
      have hne : ci ≠ c := by omega
      rw [hpres c (by omega), Tree2.get_set htop _ hci_pow hc32]
      simp only [hne, ↓reduceIte]

private def pack20 (n : Nat) (v : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => pack20 m v + v m * 2 ^ (20 * m)

private def sumVec (n : Nat) (v : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumVec m v + v m

private def vecDot (n : Nat) (viol : Nat → Bool) (v : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => vecDot m viol v + (if viol m then v m else 0)

private def countBool (n : Nat) (viol : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => countBool m viol + (if viol m then 1 else 0)

private theorem pack20_zero (n : Nat) : pack20 n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [pack20, ih]

private theorem sumVec_zero (n : Nat) : sumVec n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumVec, ih]

private theorem vecDot_zero (n : Nat) (viol : Nat → Bool) :
    vecDot n viol (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [vecDot, ih]

private theorem pack20_add (n : Nat) (v1 v2 : Nat → Nat) :
    pack20 n (fun k => v1 k + v2 k) = pack20 n v1 + pack20 n v2 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [pack20, ih, Nat.add_mul]; omega

private theorem sumVec_add (n : Nat) (v1 v2 : Nat → Nat) :
    sumVec n (fun k => v1 k + v2 k) = sumVec n v1 + sumVec n v2 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumVec, ih]; omega

private theorem vecDot_add (n : Nat) (viol : Nat → Bool) (v1 v2 : Nat → Nat) :
    vecDot n viol (fun k => v1 k + v2 k) = vecDot n viol v1 + vecDot n viol v2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [vecDot, ih]
    cases viol m <;> simp <;> omega

private theorem pack20_scale (n c : Nat) (v : Nat → Nat) :
    pack20 n (fun k => c * v k) = c * pack20 n v := by
  induction n with
  | zero => simp [pack20]
  | succ m ih => simp only [pack20, ih, Nat.mul_add, Nat.mul_assoc]

private theorem sumVec_scale (n c : Nat) (v : Nat → Nat) :
    sumVec n (fun k => c * v k) = c * sumVec n v := by
  induction n with
  | zero => simp [sumVec]
  | succ m ih => simp only [sumVec, ih, Nat.mul_add]

private theorem vecDot_scale (n c : Nat) (viol : Nat → Bool) (v : Nat → Nat) :
    vecDot n viol (fun k => c * v k) = c * vecDot n viol v := by
  induction n with
  | zero => simp [vecDot]
  | succ m ih =>
    simp only [vecDot, ih]
    cases viol m <;> simp [Nat.mul_add]

private theorem pack20_unit (n idx : Nat) (hidx : idx < n) :
    pack20 n (fun k => if k = idx then 1 else 0) = 2 ^ (20 * idx) := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [pack20]
    rcases Decidable.em (idx < m) with hlt | hlt
    · have hne : m ≠ idx := by omega
      simp [ih hlt, hne]
    · have heq : m = idx := by omega
      subst heq
      have hzero : ∀ r ≤ m, pack20 r (fun k => if k = m then 1 else 0) = 0 := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ihr =>
          have hne : r ≠ m := by omega
          simp [pack20, ihr (by omega), hne]
      simp [hzero m (Nat.le_refl m)]

private theorem sumVec_unit (n idx : Nat) (hidx : idx < n) :
    sumVec n (fun k => if k = idx then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumVec]
    rcases Decidable.em (idx < m) with hlt | hlt
    · have hne : m ≠ idx := by omega
      simp [ih hlt, hne]
    · have heq : m = idx := by omega
      subst heq
      have hzero : ∀ r ≤ m, sumVec r (fun k => if k = m then 1 else 0) = 0 := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ihr =>
          have hne : r ≠ m := by omega
          simp [sumVec, ihr (by omega), hne]
      simp [hzero m (Nat.le_refl m)]

private theorem vecDot_unit (n idx : Nat) (viol : Nat → Bool) (hidx : idx < n) :
    vecDot n viol (fun k => if k = idx then 1 else 0) = if viol idx then 1 else 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [vecDot]
    rcases Decidable.em (idx < m) with hlt | hlt
    · have hne : m ≠ idx := by omega
      simp [ih hlt, hne]
    · have heq : m = idx := by omega
      subst heq
      have hzero : ∀ r ≤ m, vecDot r viol (fun k => if k = m then 1 else 0) = 0 := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ihr =>
          have hne : r ≠ m := by omega
          simp [vecDot, ihr (by omega), hne]
      simp [hzero m (Nat.le_refl m)]

private theorem entry_le_sumVec (n : Nat) (v : Nat → Nat) {k : Nat} (hk : k < n) :
    v k ≤ sumVec n v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumVec]
    rcases Decidable.em (k < m) with hlt | hlt
    · have := ih hlt; omega
    · have heq : k = m := by omega
      subst heq; omega

private theorem pack20_lt_pow (n : Nat) (v : Nat → Nat) (hv : ∀ k < n, v k < 1048576) :
    pack20 n v < 2 ^ (20 * n) := by
  induction n with
  | zero => simp [pack20]
  | succ m ih =>
    simp only [pack20]
    have hlow := ih (fun k hk => hv k (by omega))
    have hvm : v m ≤ 1048575 := by have := hv m (by omega); omega
    have hpow : 2 ^ (20 * (m + 1)) = 2 ^ (20 * m) + 1048575 * 2 ^ (20 * m) := by
      have : 20 * (m + 1) = 20 * m + 20 := by omega
      rw [this, Nat.pow_add]
      have h20 : 2 ^ 20 = 1048576 := rfl
      rw [h20]; omega
    have hmul : v m * 2 ^ (20 * m) ≤ 1048575 * 2 ^ (20 * m) := Nat.mul_le_mul_right _ hvm
    omega

private theorem pack20_lane (n : Nat) (v : Nat → Nat) (hv : ∀ k < n, v k < 1048576)
    {k : Nat} (hk : k < n) :
    (pack20 n v / 2 ^ (20 * k)) % 1048576 = v k := by
  have hdecomp : ∀ t, k + 1 ≤ t → ∃ hi, pack20 t v = pack20 (k + 1) v + hi * 2 ^ (20 * (k + 1)) := by
    intro t ht
    induction t with
    | zero => exact False.elim (Nat.not_succ_le_zero k ht)
    | succ t iht =>
      rcases Decidable.em (t = k) with hteq | hteq
      · subst hteq; exact ⟨0, by simp⟩
      · obtain ⟨hi, hhi⟩ := iht (by omega)
        have hstep : 2 ^ (20 * t) = 2 ^ (20 * (k + 1)) * 2 ^ (20 * (t - (k + 1))) := by
          have : 20 * t = 20 * (k + 1) + 20 * (t - (k + 1)) := by omega
          rw [this, Nat.pow_add]
        refine ⟨hi + v t * 2 ^ (20 * (t - (k + 1))), ?_⟩
        simp only [pack20, hhi, hstep]
        rw [Nat.add_mul]
        have : v t * (2 ^ (20 * (k + 1)) * 2 ^ (20 * (t - (k + 1)))) =
            v t * 2 ^ (20 * (t - (k + 1))) * 2 ^ (20 * (k + 1)) := by
          rw [Nat.mul_comm (2 ^ (20 * (k + 1))), Nat.mul_assoc]
        omega
  obtain ⟨hi, hhi⟩ := hdecomp n (by omega)
  have hpos : 0 < 2 ^ (20 * k) := Nat.pow_pos (by decide)
  have hlow : pack20 k v < 2 ^ (20 * k) := pack20_lt_pow k v (fun j hj => hv j (by omega))
  have hstep : 2 ^ (20 * (k + 1)) = 2 ^ (20 * k) * 1048576 := by
    have : 20 * (k + 1) = 20 * k + 20 := by omega
    rw [this, Nat.pow_add]
  rw [hhi, pack20, hstep]
  have h1 : pack20 k v + v k * 2 ^ (20 * k) + hi * (2 ^ (20 * k) * 1048576) =
      pack20 k v + (v k + hi * 1048576) * 2 ^ (20 * k) := by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ (20 * k)), Nat.mul_assoc]; omega
  rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hv k hk)]

private theorem checkLoadsCapGo_spec (capD n rem : Nat) (ok : Bool) (mx : Nat)
    (hres : (checkLoadsCapGo capD n rem ok mx).1 = true) :
    ok = true ∧
    (∀ k < n, (rem / 2 ^ (20 * k)) % 1048576 ≤ capD) := by
  induction n generalizing rem ok mx with
  | zero =>
    simp only [checkLoadsCapGo, Bool.and_eq_true, beq_iff_eq] at hres
    exact ⟨hres.1, fun k hk => by omega⟩
  | succ m ih =>
    dsimp only [checkLoadsCapGo] at hres
    obtain ⟨hok', hcap'⟩ := ih (rem / 1048576) _ _ hres
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    refine ⟨hok'.1, fun k hk => ?_⟩
    cases k with
    | zero => simpa using hok'.2
    | succ k' =>
      have hstep : 2 ^ (20 * (k' + 1)) = 1048576 * 2 ^ (20 * k') := by
        have : 20 * (k' + 1) = 20 + 20 * k' := by omega
        rw [this, Nat.pow_add]
      rw [hstep, ← Nat.div_div_eq_div_mul]
      exact hcap' k' (by omega)

private theorem vecDot_le_cap_mul_count (capD n : Nat) (viol : Nat → Bool) (v : Nat → Nat)
    (hv : ∀ k < n, v k ≤ capD) :
    vecDot n viol v ≤ capD * countBool n viol := by
  induction n with
  | zero => simp [vecDot, countBool]
  | succ m ih =>
    simp only [vecDot, countBool]
    have h1 := ih (fun k hk => hv k (by omega))
    have h2 := hv m (by omega)
    cases viol m
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact h1
    · simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]; omega

private theorem countBool_succ_shift (n : Nat) (g : Nat → Bool) :
    countBool (n + 1) g = (if g 0 then 1 else 0) + countBool n (fun k => g (k + 1)) := by
  induction n with
  | zero => simp [countBool]
  | succ m ih =>
    rw [countBool, ih, countBool]
    omega

private theorem countViol_foldl_eq_countBool (lines : List Nat) (f : Nat → Bool) :
    lines.foldl (fun acc code => if lineViolated code f then acc + 1 else acc) 0 =
      countBool lines.length (fun k => if hk : k < lines.length then lineViolated lines[k] f else false) := by
  have hgen : ∀ (xs : List Nat) (init : Nat),
      xs.foldl (fun acc code => if lineViolated code f then acc + 1 else acc) init =
        init + countBool xs.length (fun k => if hk : k < xs.length then lineViolated xs[k] f else false) := by
    intro xs
    induction xs with
    | nil => intro init; simp [countBool]
    | cons c rest ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, countBool_succ_shift]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      have hcongr : ∀ m ≤ rest.length,
          countBool m (fun k => if hk : k < rest.length then lineViolated rest[k] f else false) =
          countBool m (fun k => if hk : k + 1 < rest.length + 1 then lineViolated (c :: rest)[k + 1] f else false) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [countBool, ihm (by omega)]
          have hlt1 : m < rest.length := by omega
          have hlt2 : m + 1 < rest.length + 1 := by omega
          simp [hlt1, hlt2]
      rw [hcongr rest.length (Nat.le_refl _)]
      cases lineViolated c f <;> simp <;> omega
  simpa using hgen lines 0

private theorem checkCircGo_spec (lines : List Nat) (lt : Tree2 (Tree2 LineInfo))
    (hlt : ∀ k (hk : k < lines.length), getLine lt k = mkLineInfo k lines[k])
    (hvalid : ∀ k (hk : k < lines.length), lines[k] / 256 < 256 ∧ lines[k] % 256 < 256)
    (f : Nat → Bool) (es : List Nat) (ok : Bool) (pm : Par8) (np : Bool) (im : Nat)
    (hres : (checkCircGo lines.length lt es ok pm np im).1 = true) :
    ok = true ∧
    ∃ v : Nat → Nat,
      (checkCircGo lines.length lt es ok pm np im).2 = im + pack20 lines.length v ∧
      sumVec lines.length v = es.length ∧
      (Bool.xor (Par8.eval pm f) np = false →
        1 ≤ vecDot lines.length
          (fun k => if hk : k < lines.length then lineViolated lines[k] f else false) v) := by
  induction es generalizing ok pm np im with
  | nil =>
    simp only [checkCircGo, Bool.and_eq_true] at hres ⊢
    refine ⟨hres.1.1, fun _ => 0, by simp [pack20_zero], by simp [sumVec_zero], fun hxor => ?_⟩
    rw [Par8.eval_of_isZero hres.1.2 f, hres.2] at hxor
    cases hxor
  | cons idx rest ih =>
    dsimp only [checkCircGo] at hres ⊢
    obtain ⟨hok', vrest, hpack, hsum, hviol⟩ := ih _ _ _ _ hres
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨hok, hidx⟩ := hok'
    have hinfo := hlt idx hidx
    have hval := hvalid idx hidx
    let code := lines[idx]
    have hu : code / 256 < 256 := hval.1
    have hv : code % 256 < 256 := hval.2
    have hw : Nat.xor (code / 256) (code % 256) < 256 := Nat.xor_lt_two_pow (n := 8) hu hv
    let v : Nat → Nat := fun k => (if k = idx then 1 else 0) + vrest k
    refine ⟨hok, v, ?_, ?_, fun hxor => ?_⟩
    · rw [hpack, pack20_add, pack20_unit lines.length idx hidx, hinfo]
      simp only [mkLineInfo]; omega
    · rw [sumVec_add, sumVec_unit lines.length idx hidx, hsum]
      simp [Nat.add_comm]
    · rw [vecDot_add, vecDot_unit lines.length idx _ hidx]
      simp only [hidx, ↓reduceDIte]
      rcases Decidable.em (lineViolated lines[idx] f = true) with hlv | hlv
      · rw [hlv]; simp
      · have hlvF : lineViolated code f = false := Bool.eq_false_iff.mpr hlv
        have heq_sign : Bool.xor (Bool.xor (f (code / 256)) (f (code % 256)))
            (f (Nat.xor (code / 256) (code % 256))) = negSign4F (code / 256) (code % 256) := by
          unfold lineViolated at hlvF
          change ((Bool.xor (Bool.xor (f (code / 256)) (f (code % 256)))
            (f (Nat.xor (code / 256) (code % 256)))) != negSign4F (code / 256) (code % 256)) = false at hlvF
          cases h1 : Bool.xor (Bool.xor (f (code / 256)) (f (code % 256)))
              (f (Nat.xor (code / 256) (code % 256))) <;>
            cases h2 : negSign4F (code / 256) (code % 256) <;>
            rw [h1, h2] at hlvF <;>
            first | rfl | cases hlvF
        have hstep_xor : Bool.xor (Par8.eval (pm.xor (getLine lt idx).tri) f)
            (Bool.xor np (getLine lt idx).isNeg) = false := by
          rw [hinfo, mkLineInfo, Par8.eval_xor, Par8.eval_ofTriple hu hv hw f]
          change Bool.xor (Bool.xor (Par8.eval pm f) (Bool.xor (Bool.xor (f (code / 256)) (f (code % 256)))
              (f (Nat.xor (code / 256) (code % 256))))) (Bool.xor np (negSign4F (code / 256) (code % 256))) = false
          rw [heq_sign]
          revert hxor
          cases Par8.eval pm f <;> cases np <;> cases negSign4F (code / 256) (code % 256) <;> decide
        have h1 := hviol hstep_xor
        omega

private theorem checkCertChunkGo_spec (lines : List Nat) (lt : Tree2 (Tree2 LineInfo))
    (hlt : ∀ k (hk : k < lines.length), getLine lt k = mkLineInfo k lines[k])
    (hvalid : ∀ k (hk : k < lines.length), lines[k] / 256 < 256 ∧ lines[k] % 256 < 256)
    (f : Nat → Bool) (cs : List (Nat × List Nat)) (ok : Bool) (totW totInc acc : Nat)
    (hres : (checkCertChunkGo lines.length lt cs ok totW totInc acc).1 = true) :
    ok = true ∧
    ∃ v : Nat → Nat,
      (checkCertChunkGo lines.length lt cs ok totW totInc acc).2.2.2 = acc + pack20 lines.length v ∧
      (checkCertChunkGo lines.length lt cs ok totW totInc acc).2.2.1 = totInc + sumVec lines.length v ∧
      (checkCertChunkGo lines.length lt cs ok totW totInc acc).2.1 - totW ≤
        vecDot lines.length (fun k => if hk : k < lines.length then lineViolated lines[k] f else false) v ∧
      totW ≤ (checkCertChunkGo lines.length lt cs ok totW totInc acc).2.1 := by
  induction cs generalizing ok totW totInc acc with
  | nil =>
    exact ⟨hres, fun _ => 0, by simp [checkCertChunkGo, pack20_zero],
      by simp [checkCertChunkGo, sumVec_zero], by simp [checkCertChunkGo, vecDot_zero],
      Nat.le_refl _⟩
  | cons pair rest ih =>
    rcases pair with ⟨w, es⟩
    dsimp only [checkCertChunkGo] at hres ⊢
    obtain ⟨hok', vrest, hpack, hinc, hdot, hge⟩ := ih _ _ _ _ hres
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨hok, hwpos⟩, hcok⟩ := hok'
    obtain ⟨_, vc, hpackC, hsumC, hviolC⟩ := checkCircGo_spec lines lt hlt hvalid f es true Par8.zero false 0 hcok
    have hge1 : 1 ≤ vecDot lines.length
        (fun k => if hk : k < lines.length then lineViolated lines[k] f else false) vc :=
      hviolC (by simp [Par8.eval_zero])
    let v : Nat → Nat := fun k => w * vc k + vrest k
    refine ⟨hok, v, ?_, ?_, ?_, by omega⟩
    · rw [hpack, pack20_add, pack20_scale, hpackC]; simp; omega
    · rw [hinc, sumVec_add, sumVec_scale, hsumC]; omega
    · rw [vecDot_add, vecDot_scale]
      have hmul : w ≤ w * vecDot lines.length
          (fun k => if hk : k < lines.length then lineViolated lines[k] f else false) vc := by
        calc w = w * 1 := (Nat.mul_one w).symm
          _ ≤ w * vecDot lines.length
                (fun k => if hk : k < lines.length then lineViolated lines[k] f else false) vc :=
              Nat.mul_le_mul_left w hge1
      omega

private theorem checkCertChunksGo_spec (lines : List Nat) (lt : Tree2 (Tree2 LineInfo))
    (hlt : ∀ k (hk : k < lines.length), getLine lt k = mkLineInfo k lines[k])
    (hvalid : ∀ k (hk : k < lines.length), lines[k] / 256 < 256 ∧ lines[k] % 256 < 256)
    (f : Nat → Bool) (ccs : List (List (Nat × List Nat))) (ok : Bool) (totW totInc acc : Nat)
    (hres : (checkCertChunksGo lines.length lt ccs ok totW totInc acc).1 = true) :
    ok = true ∧
    ∃ v : Nat → Nat,
      (checkCertChunksGo lines.length lt ccs ok totW totInc acc).2.2.2 = acc + pack20 lines.length v ∧
      (checkCertChunksGo lines.length lt ccs ok totW totInc acc).2.2.1 = totInc + sumVec lines.length v ∧
      (checkCertChunksGo lines.length lt ccs ok totW totInc acc).2.1 - totW ≤
        vecDot lines.length (fun k => if hk : k < lines.length then lineViolated lines[k] f else false) v ∧
      totW ≤ (checkCertChunksGo lines.length lt ccs ok totW totInc acc).2.1 := by
  induction ccs generalizing ok totW totInc acc with
  | nil =>
    exact ⟨hres, fun _ => 0, by simp [checkCertChunksGo, pack20_zero],
      by simp [checkCertChunksGo, sumVec_zero], by simp [checkCertChunksGo, vecDot_zero],
      Nat.le_refl _⟩
  | cons ch rest ih =>
    dsimp only [checkCertChunksGo] at hres ⊢
    rcases hch : checkCertChunkGo lines.length lt ch true 0 0 0 with ⟨cok, w1, inc1, acc1⟩
    rw [hch] at hres
    dsimp only at hres ⊢
    obtain ⟨hok', vrest, hpack, hinc, hdot, hge⟩ := ih _ _ _ _ hres
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨hok, hcok⟩ := hok'
    have hch_spec := checkCertChunkGo_spec lines lt hlt hvalid f ch true 0 0 0 (by rw [hch]; exact hcok)
    rw [hch] at hch_spec
    obtain ⟨_, vch, hpackCh, hincCh, hdotCh, _⟩ := hch_spec
    dsimp only at hpackCh hincCh hdotCh
    simp only [Nat.zero_add, Nat.sub_zero] at hpackCh hincCh hdotCh
    let v : Nat → Nat := fun k => vch k + vrest k
    refine ⟨hok, v, ?_, ?_, ?_, by omega⟩
    · rw [hpack, pack20_add, hpackCh]; omega
    · rw [hinc, sumVec_add, hincCh]; omega
    · rw [vecDot_add]; omega

/-- **Master Soundness Theorem (`parity_circuit_packing_lower_bound`):**
    For ANY 4-qubit observable configuration `mask`, ANY capacity `capD`, ANY certificate passing
    `checkPackingCert mask capD expectedSumW lineChunks certChunks = true` with
    `capD * (d - 1) < expectedSumW`, EVERY `±1` assignment `f : Nat → Bool` violates at least `d`
    commuting contexts of `mask`! Strictly zero Mathlib and ZERO `Classical.choice`. -/
public theorem parity_circuit_packing_lower_bound (mask capD expectedSumW d : Nat)
    (lineChunks : List (List Nat)) (certChunks : List (List (Nat × List Nat)))
    (hok : checkPackingCert mask capD expectedSumW lineChunks certChunks = true)
    (hgt : capD * (d - 1) < expectedSumW)
    (f : Nat → Bool) :
    d ≤ cfgViolCount mask f := by
  unfold checkPackingCert runPackingCert runPackingCertOnLines at hok
  dsimp only at hok
  split at hok
  · cases hok
  · rename_i hfl_not
    have hfl : (lineChunks.flatten == cfgLines mask && decide (capD < 1048576)) = true := by
      cases h : (lineChunks.flatten == cfgLines mask && decide (capD < 1048576))
      · exfalso; exact hfl_not (by simp [h])
      · rfl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfl
    obtain ⟨hflat_eq, hcap_lt⟩ := hfl
    rcases hblt : buildLineTableGo lineChunks 0 true (Tree2.mkConst (Tree2.mkConst badLine 6) 5) with ⟨tok, lt⟩
    rw [hblt] at hok; dsimp only at hok
    split at hok
    · cases hok
    · rename_i htok_not
      have htok : tok = true := by cases tok <;> simp_all
      rcases hcc : checkCertChunksGo (cfgLines mask).length lt certChunks true 0 0 0 with ⟨cok, totW, totInc, acc⟩
      rw [hcc] at hok; dsimp only at hok
      rcases hlc : checkLoadsCapGo capD (cfgLines mask).length acc true 0 with ⟨lok, maxLoad⟩
      rw [hlc] at hok; dsimp only at hok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hcok, hlok⟩, htotW⟩, hinc_lt⟩ := hok
      have hbt_spec := buildLineTableGo_spec lineChunks 0 true (Tree2.mkConst (Tree2.mkConst badLine 6) 5)
        (Tree2.hasDepth_mkConst _ 5) (by rw [hblt]; exact htok)
      rw [hblt] at hbt_spec
      have hlt_get : ∀ k (hk : k < (cfgLines mask).length), getLine lt k = mkLineInfo k (cfgLines mask)[k] := by
        intro k hk
        have hk' : k < lineChunks.flatten.length := by rw [hflat_eq]; exact hk
        have h1 := hbt_spec.2.1 k hk'
        simp only [Nat.zero_mul, Nat.zero_add] at h1
        rw [h1, getElem_eq_of_list_eq hflat_eq hk' hk]
      have hval : ∀ k (hk : k < (cfgLines mask).length),
          (cfgLines mask)[k] / 256 < 256 ∧ (cfgLines mask)[k] % 256 < 256 :=
        fun k hk => cfgLines_valid mask (cfgLines mask)[k] (List.getElem_mem hk)
      have hcc_spec := checkCertChunksGo_spec (cfgLines mask) lt hlt_get hval f certChunks true 0 0 0
        (by rw [hcc]; exact hcok)
      rw [hcc] at hcc_spec
      obtain ⟨_, v, hacc_eq, hinc_eq, hdot_ge, _⟩ := hcc_spec
      simp only [Nat.zero_add, Nat.sub_zero] at hacc_eq hinc_eq hdot_ge
      have hsum_lt : sumVec (cfgLines mask).length v < 1048576 := by omega
      have hv_lt : ∀ k < (cfgLines mask).length, v k < 1048576 := fun k hk =>
        Nat.lt_of_le_of_lt (entry_le_sumVec (cfgLines mask).length v hk) hsum_lt
      have hlc_spec := checkLoadsCapGo_spec capD (cfgLines mask).length acc true 0 (by rw [hlc]; exact hlok)
      have hv_cap : ∀ k < (cfgLines mask).length, v k ≤ capD := fun k hk => by
        rw [← pack20_lane (cfgLines mask).length v hv_lt hk, ← hacc_eq]
        exact hlc_spec.2 k hk
      have hdot_le := vecDot_le_cap_mul_count capD (cfgLines mask).length
        (fun k => if hk : k < (cfgLines mask).length then lineViolated (cfgLines mask)[k] f else false) v hv_cap
      have hcount_eq := countViol_foldl_eq_countBool (cfgLines mask) f
      unfold cfgViolCount linesViolCount
      rw [hcount_eq]
      -- `capD * (d - 1) < expectedSumW = totW ≤ vecDot ≤ capD * countBool` → `d ≤ countBool`!
      have hstrict : capD * (d - 1) < capD * countBool (cfgLines mask).length
          (fun k => if hk : k < (cfgLines mask).length then lineViolated (cfgLines mask)[k] f else false) := by
        omega
      rcases Decidable.em (d = 0) with hd0 | hd0
      · omega
      · have hlt_cnt : d - 1 < countBool (cfgLines mask).length
            (fun k => if hk : k < (cfgLines mask).length then lineViolated (cfgLines mask)[k] f else false) := by
          rcases Nat.lt_or_ge (d - 1) (countBool (cfgLines mask).length
              (fun k => if hk : k < (cfgLines mask).length then lineViolated (cfgLines mask)[k] f else false)) with hlt | hge
          · exact hlt
          · have hle := Nat.mul_le_mul_left capD hge
            omega
        omega

/-! ### Part 5. Canonical Four-Way FNV-1a64 Parity Digest & Four Exact Closures -/

@[expose] public def hashLinesAndLoadsGo (lines : List Nat) (rem : Nat) (h : Nat) : Nat :=
  match lines with
  | [] => h
  | code :: rest =>
    let u := code / 256
    let v := code % 256
    let ns := if negSign4F u v then 1 else 0
    let load := rem % 1048576
    let h1 := fnv1aU16LEN h code
    let h2 := fnv1aByteN h1 ns
    let h3 := fnv1aU16LEN h2 load
    hashLinesAndLoadsGo rest (rem / 1048576) h3

/-- Run single-pass geometry + packing check + witness check + canonical FNV-1a64 digest update. -/
@[expose] public def verifyAndHashConfig (mask witMask expPts expLines exactD capD expectedSumW : Nat)
    (lineChunks : List (List Nat)) (certChunks : List (List (Nat × List Nat))) (h0 : Nat) :
    Bool × Nat :=
  let pts := cfgPoints mask
  let lines := cfgLinesOfPts mask pts
  let (ok, acc, maxLoad) := runPackingCertOnLines lines capD expectedSumW lineChunks certChunks
  let witV := linesViolCount lines (bitAt witMask)
  let nCircs := certChunks.flatten.length
  if !(ok && (pts.length == expPts) && (lines.length == expLines) && (witV == exactD)) then (false, 0)
  else
    let h1 := [pts.length, lines.length, exactD, capD, expectedSumW, nCircs, maxLoad].foldl fnv1aU16LEN h0
    (true, hashLinesAndLoadsGo lines acc h1)

/-- Canonical `QCB-010` 64-bit FNV-1a cross-language parity digest across all four configurations. -/
@[expose] public def qqExactFnv1a64 : Nat :=
  let (_, h1) := verifyAndHashConfig k95Mask k95WitMask 95 635 55 100 5423 k95LineChunks k95CertChunks 0xcbf29ce484222325
  let (_, h2) := verifyAndHashConfig k103Mask k103WitMask 103 759 107 240 25441 k103LineChunks k103CertChunks h1
  let (_, h3) := verifyAndHashConfig sb4FlipMask sb4FlipWitMask 135 1063 123 360 44010 sb4FlipLineChunks sb4FlipCertChunks h2
  let (_, h4) := verifyAndHashConfig sbAugMask sbAugWitMask 143 1219 127 240 30254 sbAugLineChunks sbAugCertChunks h3
  h4

private theorem k95_vh_ok :
    verifyAndHashConfig k95Mask k95WitMask 95 635 55 100 5423 k95LineChunks k95CertChunks 0xcbf29ce484222325 =
      (true, 0x2e927ac597b8b7fb) := by
  decide +kernel

private theorem k103_vh_ok :
    verifyAndHashConfig k103Mask k103WitMask 103 759 107 240 25441 k103LineChunks k103CertChunks 0x2e927ac597b8b7fb =
      (true, 0xf557dafca73ae37f) := by
  decide +kernel

private theorem sb4flip_vh_ok :
    verifyAndHashConfig sb4FlipMask sb4FlipWitMask 135 1063 123 360 44010 sb4FlipLineChunks sb4FlipCertChunks 0xf557dafca73ae37f =
      (true, 0x3a62aa5f6308d1f7) := by
  decide +kernel

private theorem sb_aug_vh_ok :
    verifyAndHashConfig sbAugMask sbAugWitMask 143 1219 127 240 30254 sbAugLineChunks sbAugCertChunks 0x3a62aa5f6308d1f7 =
      (true, 0x6dd2e4a1bc9d39bd) := by
  decide +kernel

private theorem extract_all_of_vh {mask witMask expPts expLines exactD capD sumW : Nat}
    {lc : List (List Nat)} {cc : List (List (Nat × List Nat))} {h0 h1 : Nat}
    (hv : verifyAndHashConfig mask witMask expPts expLines exactD capD sumW lc cc h0 = (true, h1)) :
    cfgPointCount mask = expPts ∧
    (cfgLines mask).length = expLines ∧
    checkPackingCert mask capD sumW lc cc = true ∧
    cfgViolCount mask (bitAt witMask) = exactD := by
  unfold verifyAndHashConfig at hv
  unfold cfgPointCount checkPackingCert runPackingCert cfgViolCount cfgLines
  dsimp only at hv ⊢
  rcases hr : runPackingCertOnLines (cfgLinesOfPts mask (cfgPoints mask)) capD sumW lc cc with ⟨ok, acc, mx⟩
  rw [hr] at hv
  dsimp only at hv ⊢
  split at hv
  · cases hv
  · rename_i hnot
    have hboth : (ok && ((cfgPoints mask).length == expPts) &&
        ((cfgLinesOfPts mask (cfgPoints mask)).length == expLines) &&
        (linesViolCount (cfgLinesOfPts mask (cfgPoints mask)) (bitAt witMask) == exactD)) = true := by
      cases h : (ok && ((cfgPoints mask).length == expPts) &&
          ((cfgLinesOfPts mask (cfgPoints mask)).length == expLines) &&
          (linesViolCount (cfgLinesOfPts mask (cfgPoints mask)) (bitAt witMask) == exactD))
      · exfalso; exact hnot (by simp [h])
      · rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hboth
    exact ⟨hboth.1.1.2, hboth.1.2, hboth.1.1.1, hboth.2⟩

/-- `QCB-010` (T10a): **General `GF(2)` Parity-Circuit Packing Soundness & Exact `d(K_95) = 55`.** -/
public theorem t10a_parity_circuit_packing_soundness_and_k95_exact_55 :
    (∀ (mask capD expectedSumW d : Nat) (lc : List (List Nat)) (cc : List (List (Nat × List Nat))),
      checkPackingCert mask capD expectedSumW lc cc = true →
      capD * (d - 1) < expectedSumW →
      ∀ f : Nat → Bool, d ≤ cfgViolCount mask f) ∧
    cfgPointCount k95Mask = 95 ∧
    (cfgLines k95Mask).length = 635 ∧
    (∀ f : Nat → Bool, 55 ≤ cfgViolCount k95Mask f) ∧
    cfgViolCount k95Mask (bitAt k95WitMask) = 55 := by
  have ⟨hp, hl, hc, hw⟩ := extract_all_of_vh k95_vh_ok
  exact ⟨parity_circuit_packing_lower_bound, hp, hl,
    parity_circuit_packing_lower_bound k95Mask 100 5423 55 k95LineChunks k95CertChunks hc (by decide), hw⟩

/-- `QCB-010` (T10b): **Exact Contextuality Degree `d(K_103) = 107` (`103` pts, `759` lines).** -/
public theorem t10b_k103_exact_107 :
    cfgPointCount k103Mask = 103 ∧
    (cfgLines k103Mask).length = 759 ∧
    (∀ f : Nat → Bool, 107 ≤ cfgViolCount k103Mask f) ∧
    cfgViolCount k103Mask (bitAt k103WitMask) = 107 := by
  have ⟨hp, hl, hc, hw⟩ := extract_all_of_vh k103_vh_ok
  exact ⟨hp, hl,
    parity_circuit_packing_lower_bound k103Mask 240 25441 107 k103LineChunks k103CertChunks hc (by decide), hw⟩

/-- `QCB-010` (T10c): **Exact Contextuality Degree `d(S_B^(4)) = 123` (`+64` Above Spectral Floor `59`).** -/
public theorem t10c_sb4flip_exact_123_beats_floor_by_64 :
    cfgPointCount sb4FlipMask = 135 ∧
    (cfgLines sb4FlipMask).length = 1063 ∧
    123 - 59 = 64 ∧
    (∀ f : Nat → Bool, 123 ≤ cfgViolCount sb4FlipMask f) ∧
    cfgViolCount sb4FlipMask (bitAt sb4FlipWitMask) = 123 := by
  have ⟨hp, hl, hc, hw⟩ := extract_all_of_vh sb4flip_vh_ok
  exact ⟨hp, hl, by decide,
    parity_circuit_packing_lower_bound sb4FlipMask 360 44010 123 sb4FlipLineChunks sb4FlipCertChunks hc (by decide), hw⟩

/-- `QCB-010` (T10d): **Exact `d(S_B^+) = 127` & Four-Way Bit-Exact FNV-1a64 Digest `0x6dd2e4a1bc9d39bd`.** -/
public theorem t10d_sb_aug_exact_127_and_qq_digest :
    cfgPointCount sbAugMask = 143 ∧
    (cfgLines sbAugMask).length = 1219 ∧
    (∀ f : Nat → Bool, 127 ≤ cfgViolCount sbAugMask f) ∧
    cfgViolCount sbAugMask (bitAt sbAugWitMask) = 127 ∧
    qqExactFnv1a64 = qqExactExpectedDigest := by
  have ⟨hp, hl, hc, hw⟩ := extract_all_of_vh sb_aug_vh_ok
  refine ⟨hp, hl,
    parity_circuit_packing_lower_bound sbAugMask 240 30254 127 sbAugLineChunks sbAugCertChunks hc (by decide),
    hw, ?_⟩
  unfold qqExactFnv1a64
  dsimp only
  rw [k95_vh_ok]
  dsimp only
  rw [k103_vh_ok]
  dsimp only
  rw [sb4flip_vh_ok]
  dsimp only
  rw [sb_aug_vh_ok]
  rfl

end PauliDoilyBridge.QuasiQuadricExact
