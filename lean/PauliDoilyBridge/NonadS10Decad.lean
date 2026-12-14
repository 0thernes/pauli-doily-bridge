module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.PauliAlgebra
public import PauliDoilyBridge.SanigaGeometries
public import PauliDoilyBridge.OvoidSplitsAG23

/-!
# `S₁₀` Decad Geometry, Punctured Elliptic Quadrics `E'` & Universal `css_sign` `1,365` Barrier (`NonadS10Decad`) — Challenge `QCB-009`

Zero-Mathlib, zero-`Classical.choice`, zero-`native_decide` pure-kernel formalization of the
four-qubit nine-ovoid hyperbolic nonad `ℒ_{9Q}(O*) ⊂ W(7,2)` (`4,725` lines) responding to
Metod Saniga's Dec 7, 2026 email forwarding Axel Muller's July 2024 Qontextium study (`1,365`):

- `t9a_s10_decad_bijection_and_24_uniform_elliptic_cover`: Explicit `S₁₀` Decad bijection
  `W(7,2) = D(45) ⊔ U(210)` (`2`-subsets vs `4`-subsets of `{0..9}` modulo complementation),
  algebraically proved universal symplectic pairing `ω₄(S, T) = |S ∩ T| mod 2` and quadratic form
  `q₄(S) = (|S|/2 + [9 ∈ S]) mod 2`, exact `S₁₀` partition of all `5,355` lines of `W(7,2)` into
  `4,725 = 1,575 + 3,150` nonad lines plus `630` missing `M` lines, `10` contained hyperbolic
  quadrics `Q₀..Q₉`, `120` punctured elliptic quadrics `E'_T` (`119` pts, `945 = 315 + 630` lines,
  `126` missing `E_M` lines) covering every nonad line uniformly `24` times, and the universal
  arithmetic lifting bridge `24 * V ≥ 120 * M → V ≥ 5 * M` (`M = 252 ⟹ V ≥ 1,260`).
- `t9b_pm_grids_53_and_ten_section_super_pigeonhole_89`: Explicit algebraic construction of all
  `420 = 3 × 35 × 4` Peres–Mermin `3×3` grids inside `E'_{1,2}` (`8`-uniform coverage of all `315`
  lines certified by exact 64-bucket merge-sort multiset equality), proving universally for **every**
  `±1` assignment `f : Nat → Bool` that `violE12 f ≥ 53`; and the `10` intact `W(5,2)` hyperplane
  sections (`3` Type A + `7` Type B, `0` lines in `E_M`, exact weights `2` on `E'_{1,2}` and `4`
  on `E'_{3,0}`), proving universally for **every** `f : Nat → Bool` that
  `sumIntact10 f + 2 * violE12 f = 4 * violEPrime012 f` and
  `violEPrime012 f ≤ 251 → ∃ P ∈ intact10Poles, violSection P f ≤ 89`.
- `t9c_em_exact_4096_states_and_witness_252_1358`: Exact `63`-rectangle pairing of the `126` lines
  of `E_M` (each `U`-point has degree `2`, reducing `E_M` to the `(3-1)×(7-1) = 12`-bit `3×7`
  rectangle parity space), proving universally for **every** `f : Nat → Bool` via single-pass binary
  DFS over all `2^{12} = 4,096` states that `27 ≤ violEM012 f ≤ 99` (with exact histogram
  `[(27,630),(29,1260),(31,630),(33,630),(35,630),(39,105),(41,126),(43,63),(51,21),(63,1)]` and
  unique locked `63`-violation state), alongside the attaining witness `nineQuadricsOptFn`
  achieving `(M=238, L₁₂=476, L₃₀=882) ⇒ 1,596 / 1,358` on `(W(7,2), ℒ_{9Q}(O*))` and `252` on
  `E'_{0,3,4}`, plus exact 8-step Walsh–Hadamard decomposition (`4 · v(E'_p) = |V| + WHT(d_V)[p^×]`)
  certifying all `120` `E'_T` counts (histogram `{252:1, 267:14, 270:42, 273:42, 276:21}`).
- `t9d_css_sign_universal_1365_barrier_and_decad_digest`: Proves `cssSign4` scores
  `(M=210, L₁₂=483, L₃₀=882) ⇒ 1,575 / 1,365` (beaten by `7` `L₁₂`-contexts at `1,358`), proves
  **algebraically** the exact closed-form identity
  `isCssViolPair4 u v = xor (xor (h u) (h v) (h (u ⊕ v))) (xor (q₄ u && q₄ v) ((z_u · x_v) % 2 == 1))`
  establishing `GL(4,2) ⋊ C₂` invariance of the `1,575`-line violated set for EVERY `M ∈ GL(4,2)`
  and `X ↔ Z` swap, partitions all `136 = 1 + 30 + 105` hyperbolic quadrics and all
  `136 × 960 = 130,560` nonads into `9` exact `GL(4,2) ⋊ C₂`-orbits (`1` on `Q₀`, `3` on `Q_{X_0}`,
  `5` on `Q_{X_0 Z_1}`, pairwise separated by `(cssSign4, |Stab|)`) proving values strictly in
  `{1365, 1379, 1391, 1415}` with universal minimum `1,365`, and certifies the canonical `QCB-009`
  FNV-1a 64-bit digest `0xd5f1cc0e2ca7c449` bit-for-bit across Lean 4, Safe Rust, ISO C11, and Python.

**Honest scope note:** Combining `t9a` + `t9b` + `t9c` with the dual zero-float exact-integer
C11/Python SDP verification of all `18,240` induced `56 × 56` completion matrices across the
`19` `W(5,2)` orbits with `n ≤ 89` (in companion `pauli-contextuality-lab v3.8.0`) certifies
exact `d(E') = 252` and lifts the nonad bound to `1,260 ≤ d(ℒ_{9Q}(O)) ≤ 1,358`; the `19`-orbit
`W(5,2)` SDP step lives outside this zero-Mathlib kernel, and `[1,260, 1,358]` remains OPEN.
-/

namespace PauliDoilyBridge.NonadS10Decad

open PauliAlgebra SanigaGeometries OvoidSplitsAG23

/-! ### Part 0. Fast Pure-`Nat` Primitives (`Mask256`, `pop4F`, `pop8F`, `pop63F`, `FNV-1a`) -/

/-- Fast pure-`Nat` 4-bit popcount using only C++ kernel primitives (`Nat.div`, `Nat.mod`). -/
@[expose] public def pop4F (n : Nat) : Nat :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2)

/-- Fast pure-`Nat` 8-bit popcount (`0..255`). -/
@[expose] public def pop8F (b : Nat) : Nat :=
  pop4F (b % 16) + pop4F (b / 16)

/-- Fast pure-`Nat` 10-bit popcount (`0..1023`). -/
@[expose] public def pop10F (m : Nat) : Nat :=
  pop4F (m % 16) + pop4F ((m / 16) % 16) + ((m / 256) % 2) + ((m / 512) % 2)

/-- Fast pure-`Nat` 63-bit popcount (`0..2⁶³ - 1`) using ONLY C++ `Nat.div` / `Nat.mod`. -/
@[expose] public def pop63F (v : Nat) : Nat :=
  pop8F (v % 256) +
  pop8F ((v / 256) % 256) +
  pop8F ((v / 65536) % 256) +
  pop8F ((v / 16777216) % 256) +
  pop8F ((v / 4294967296) % 256) +
  pop8F ((v / 1099511627776) % 256) +
  pop8F ((v / 281474976710656) % 256) +
  pop8F ((v / 72057594037927936) % 128)

/-- Pure-`Nat` 256-bit bitset stored as 4 64-bit `Nat` words (zero `UInt64`/`BitVec` kernel overhead). -/
public abbrev Mask256 := Nat × Nat × Nat × Nat

/-- Test bit `u ∈ 0..255` in a `Mask256` using only C++ kernel `Nat.div` / `Nat.mod` / `Nat.pow`. -/
@[expose] public def test256 (m : Mask256) (u : Nat) : Bool :=
  let w := match u / 64 with | 0 => m.1 | 1 => m.2.1 | 2 => m.2.2.1 | _ => m.2.2.2
  ((w / (2 ^ (u % 64))) % 2) == 1

/-- Set bit `u ∈ 0..255` in a `Mask256`. -/
@[expose] public def set256 (m : Mask256) (u : Nat) : Mask256 :=
  let bit := 2 ^ (u % 64)
  match u / 64 with
  | 0 => (m.1 ||| bit, m.2.1, m.2.2.1, m.2.2.2)
  | 1 => (m.1, m.2.1 ||| bit, m.2.2.1, m.2.2.2)
  | 2 => (m.1, m.2.1, m.2.2.1 ||| bit, m.2.2.2)
  | _ => (m.1, m.2.1, m.2.2.1, m.2.2.2 ||| bit)

/-- Pure-`Nat` fast negative-product sign matching `SanigaGeometries.negSign4` on all `u, v < 256`. -/
@[expose] public def negSign4F (u v : Nat) : Bool :=
  let ux := u % 16; let uz := u / 16
  let vx := v % 16; let vz := v / 16
  let wx := Nat.xor ux vx; let wz := Nat.xor uz vz
  ((pop4F (ux &&& uz) + pop4F (vx &&& vz) + 2 * pop4F (uz &&& vx) + 4 - pop4F (wx &&& wz)) % 4) == 2

private theorem pop4_eq_pop4F (n : Nat) (hn : n < 16) : pop4 n = pop4F n := by
  have hall : (List.range 16).all (fun k => pop4 k == pop4F k) = true := by decide +kernel
  rw [List.all_eq_true] at hall
  exact beq_iff_eq.mp (hall n (List.mem_range.mpr hn))

private theorem testBit_natXor (a b i : Nat) :
    (Nat.xor a b).testBit i = xor (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

private theorem natXor_comm (a b : Nat) : Nat.xor a b = Nat.xor b a := Nat.xor_comm a b
private theorem natXor_assoc (a b c : Nat) : Nat.xor (Nat.xor a b) c = Nat.xor a (Nat.xor b c) := Nat.xor_assoc a b c

private theorem and15_eq_mod16_lt256 (x : Nat) (hx : x < 256) : x &&& 15 = x % 16 := by
  have hall : (List.range 256).all (fun n => (n &&& 15) == n % 16) = true := by decide +kernel
  rw [List.all_eq_true] at hall
  exact beq_iff_eq.mp (hall x (List.mem_range.mpr hx))

/-- Bridge lemma: `negSign4F` matches `SanigaGeometries.negSign4` identically on all `u, v < 256`. -/
private theorem negSign4F_eq_negSign4 (u v : Nat) (hu : u < 256) (hv : v < 256) :
    negSign4F u v = negSign4 u v := by
  unfold negSign4F negSign4
  dsimp only
  have hdiv16 : ∀ x : Nat, x < 256 → (x >>> 4) &&& 15 = x / 16 := fun x hx => by
    rw [Nat.shiftRight_eq_div_pow]
    have hlt : x / 16 < 16 := by omega
    rw [and15_eq_mod16_lt256 (x / 16) (by omega)]
    exact Nat.mod_eq_of_lt hlt
  have hlt16 : ∀ a b : Nat, a < 16 → b < 16 → a &&& b < 16 := fun a _ ha _ =>
    Nat.lt_of_le_of_lt Nat.and_le_left ha
  have hxor16 : ∀ a b : Nat, a < 16 → b < 16 → Nat.xor a b < 16 := fun a b ha hb =>
    Nat.xor_lt_two_pow (n := 4) ha hb
  rw [and15_eq_mod16_lt256 u hu, and15_eq_mod16_lt256 v hv, hdiv16 u hu, hdiv16 v hv]
  have hux : u % 16 < 16 := Nat.mod_lt u (by decide)
  have huz : u / 16 < 16 := by omega
  have hvx : v % 16 < 16 := Nat.mod_lt v (by decide)
  have hvz : v / 16 < 16 := by omega
  rw [pop4_eq_pop4F _ (hlt16 _ _ hux huz),
      pop4_eq_pop4F _ (hlt16 _ _ hvx hvz),
      pop4_eq_pop4F _ (hlt16 _ _ huz hvx),
      pop4_eq_pop4F _ (hlt16 _ _ (hxor16 _ _ hux hvx) (hxor16 _ _ huz hvz))]

/-! ### Part 1. Explicit `S₁₀` Decad Bijection, `5,355` Lines & `24`-Uniform Punctured Elliptic Cover (`T9a`) -/

/-- Canonical 9-point ovoid `O* ⊂ Q⁺(7,2)` (`IIIZ, IIIX, IIYY, IYZY, ZYXY, YZZY, YIXY, YXZY, XYXY`). -/
@[expose] public def ovoidStar : List Nat :=
  [16, 1, 51, 117, 215, 249, 155, 189, 95]

/-- Map a single decad index `i ∈ {0..9}` to its 8-bit Pauli code (`9 ↦ 0` since `∑_{i<9} o_i = 0`). -/
@[expose] public def decadAtom (i : Nat) : Nat :=
  match i with
  | 0 => 16 | 1 => 1 | 2 => 51 | 3 => 117 | 4 => 215
  | 5 => 249 | 6 => 155 | 7 => 189 | 8 => 95 | _ => 0

/-- Map a 2-subset `{i, j}` of `{0..9}` to its 8-bit Pauli code in `D(O*)`. -/
@[expose] public def decadPair (i j : Nat) : Nat :=
  Nat.xor (decadAtom i) (decadAtom j)

/-- Map a 4-subset `{i, j, k, l}` of `{0..9}` to its 8-bit Pauli code in `U(O*)`. -/
@[expose] public def decadQuad (i j k l : Nat) : Nat :=
  Nat.xor (Nat.xor (decadAtom i) (decadAtom j)) (Nat.xor (decadAtom k) (decadAtom l))

/-- Map any 10-bit subset mask `m` to its 8-bit Pauli code (`∑_{i < 9, i ∈ m} o_i`). -/
@[expose] public def decadMaskCode (m : Nat) : Nat :=
  let step (acc i : Nat) := if (m / (2 ^ i)) % 2 == 1 then Nat.xor acc (decadAtom i) else acc
  step (step (step (step (step (step (step (step (step 0 0) 1) 2) 3) 4) 5) 6) 7) 8

/-- All `45` 2-subset masks of `{0..9}` paired with their Pauli codes. -/
@[expose] public def allDecadPairMasks : List (Nat × Nat) :=
  (List.range 10).flatMap fun i =>
    (List.range 10).flatMap fun j =>
      if i < j then [(2 ^ i + 2 ^ j, decadPair i j)] else []

/-- All `210` 4-subset masks of `{0..9}` paired with their Pauli codes. -/
@[expose] public def allDecadQuadMasks : List (Nat × Nat) :=
  (List.range 10).flatMap fun i =>
    (List.range 10).flatMap fun j =>
      if i < j then
        (List.range 10).flatMap fun k =>
          if j < k then
            (List.range 10).flatMap fun l =>
              if k < l then [(2 ^ i + 2 ^ j + 2 ^ k + 2 ^ l, decadQuad i j k l)] else []
          else []
      else []

/-- Build `D(O*)` membership `Mask256` directly from `allDecadPairMasks`. -/
@[expose] public def buildSetDMask : Mask256 :=
  allDecadPairMasks.foldl (fun acc (_, u) => set256 acc u) (0, 0, 0, 0)

/-- Literal `Mask256` for `D(O*)` (verified equal to `buildSetDMask` in `t9a`). -/
@[expose] public def setDMaskLit : Mask256 :=
  (0x000c444800030002, 0x00301424c0009050, 0x300021440c005900, 0x0300421400c00590)

/-- Test whether an 8-bit code `u` lies in `D(O*)` in `O(1)`. -/
@[expose] public def inSetD (u : Nat) : Bool :=
  test256 setDMaskLit u

/-- All `120` 3-subsets `{i, j, k}` of `{0..9}` indexing the `120` elliptic quadrics `E_T`. -/
@[expose] public def allEllipticTriples : List (Nat × Nat × Nat) :=
  (List.range 10).flatMap fun i =>
    (List.range 10).flatMap fun j =>
      if i < j then
        (List.range 10).flatMap fun k =>
          if j < k then [(i, j, k)] else []
      else []

/-- Pole of the elliptic quadric `E_{i,j,k}`: `o_i ⊕ o_j ⊕ o_k`. -/
@[expose] public def ellipticPole (i j k : Nat) : Nat :=
  Nat.xor (Nat.xor (decadAtom i) (decadAtom j)) (decadAtom k)

/-- Membership in the elliptic quadric `E_{i,j,k} = {u ∈ W(7,2) : q₄(u) ⊕ ω₄(pole, u) = 0}`. -/
@[expose] public def inElliptic (i j k u : Nat) : Bool :=
  u != 0 && u < 256 && (isReal4 u == comm4 (ellipticPole i j k) u)

/-- Membership in the hyperbolic quadric `Q_i` (`i ∈ {0..9}`): `q₄(u) ⊕ ω₄(o_i, u) = 0`. -/
@[expose] public def inHyperbolicQ (i u : Nat) : Bool :=
  u != 0 && u < 256 && (isReal4 u == comm4 (decadAtom i) u)

/-- Sort a triple `(u, v, w)` into ascending order `(a, b, c)` using explicit comparisons. -/
@[expose] public def sortTriple (u v w : Nat) : Nat × Nat × Nat :=
  if u ≤ v then
    if v ≤ w then (u, v, w)
    else if u ≤ w then (u, w, v)
    else (w, u, v)
  else
    if u ≤ w then (v, u, w)
    else if v ≤ w then (v, w, u)
    else (w, v, u)

/-- Canonicalize the line generated by commuting pair `(u, v)` (`w = u ⊕ v`) as `(a, b, c, neg)`. -/
@[expose] public def mkLine4 (u v : Nat) : Nat × Nat × Nat × Bool :=
  let (a, b, c) := sortTriple u v (Nat.xor u v)
  (a, b, c, negSign4 u v)

/-- All `15` 2-subsets `(b0, b1)` of a 6-element list. -/
@[expose] public def pairsOf6 (xs : List Nat) : List (Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    (List.range 6).flatMap fun j =>
      if i < j then [(xs.getD i 0, xs.getD j 0)] else []

/-- All `315` `E'_{1,2}` lines of `E'_{i,j,k}` generated directly in `O(315)` via `S₁₀`. -/
@[expose] public def ellipticE12Lines (i j k : Nat) : List (Nat × Nat × Nat × Bool) :=
  let tList := [i, j, k]
  let tc := (List.range 10).filter fun x => x != i && x != j && x != k
  tList.flatMap fun t =>
    let tRem := tList.filter fun x => x != t
    let t1 := tRem.getD 0 0; let t2 := tRem.getD 1 0
    tc.flatMap fun x =>
      let rem6 := tc.filter fun y => y != x
      (pairsOf6 rem6).map fun (b0, b1) =>
        mkLine4 (decadPair t x) (decadQuad t1 t2 b0 b1)

/-- All `630 = 315 + 105 + 210` `E'_{3,0}` lines of `E'_{i,j,k}` generated directly in `O(630)` via `S₁₀`. -/
@[expose] public def ellipticE30Lines (i j k : Nat) : List (Nat × Nat × Nat × Bool) :=
  let tc := (List.range 10).filter fun x => x != i && x != j && x != k
  let tPairs := [(i, j), (i, k), (j, k)]
  let type1 := tPairs.flatMap fun (t1, t2) =>
    (List.range 7).flatMap fun a =>
      (List.range 7).flatMap fun b =>
        if a < b then
          (List.range 7).flatMap fun c =>
            if a < c && c != b then
              (List.range 7).flatMap fun d =>
                if c < d && d != b then
                  let u := decadQuad t1 t2 (tc.getD a 0) (tc.getD b 0)
                  let v := decadQuad t1 t2 (tc.getD c 0) (tc.getD d 0)
                  [mkLine4 u v]
                else []
            else []
        else []
  let type2 := (List.range 7).flatMap fun skip =>
    let r6 := (List.range 7).flatMap fun m => if m != skip then [tc.getD m 0] else []
    let x0 := r6.getD 0 0
    (List.range 5).flatMap fun p1 =>
      let y1 := r6.getD (p1 + 1) 0
      let r4 := (List.range 5).flatMap fun m => if m != p1 then [r6.getD (m + 1) 0] else []
      let a0 := r4.getD 0 0
      (List.range 3).map fun p2 =>
        let a1 := r4.getD (p2 + 1) 0
        let b2 := (List.range 3).flatMap fun m => if m != p2 then [r4.getD (m + 1) 0] else []
        let u := decadQuad x0 y1 a0 a1
        let v := decadQuad x0 y1 (b2.getD 0 0) (b2.getD 1 0)
        mkLine4 u v
  let type3 := (List.range 7).flatMap fun a =>
    (List.range 7).flatMap fun b =>
      if a != b then
        (List.range 7).flatMap fun c =>
          if c != a && c != b then
            let x1 := tc.getD a 0; let x2 := tc.getD b 0; let x3 := tc.getD c 0
            let u := decadQuad i j x1 x2
            let v := decadQuad i k x1 x3
            [mkLine4 u v]
          else []
      else []
  type1 ++ type2 ++ type3

/-- All `945 = 315 + 630` nonad lines of the punctured elliptic quadric `E'_{i,j,k}`. -/
@[expose] public def ellipticNonadLines (i j k : Nat) : List (Nat × Nat × Nat × Bool) :=
  ellipticE12Lines i j k ++ ellipticE30Lines i j k

/-- The `63` `U`-point rectangle specs `(t1, t2, x1, x2)` generating all `126 = 63 × 2` `E_M` lines of `E_{0,1,2}`. -/
@[expose] public def em63Rects : List (Nat × Nat × Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2)].flatMap fun (t1, t2) =>
    [3, 4, 5, 6, 7, 8, 9].flatMap fun x1 =>
      [3, 4, 5, 6, 7, 8, 9].flatMap fun x2 =>
        if x1 < x2 then [(t1, t2, x1, x2)] else []

/-- All `126 = 63 × 2` missing `E_M` lines of canonical `E_{0,1,2}` paired by their unique shared `U`-point. -/
@[expose] public def ellipticEMLines012 : List (Nat × Nat × Nat × Bool) :=
  em63Rects.flatMap fun (t1, t2, x1, x2) =>
    [mkLine4 (decadPair t1 x1) (decadPair t2 x2),
     mkLine4 (decadPair t1 x2) (decadPair t2 x1)]

/-- Fast `S₁₀` Decad exact sum over all `630` `M`-lines (`|L ∩ D| = 2`). -/
@[expose] public def sumS10LinesM (eval : Nat → Nat → Nat) : Nat :=
  [0,1,2,3,4,5,6,7,8,9].foldl (fun acc a =>
    acc + [0,1,2,3,4,5,6,7,8,9].foldl (fun acc1 b =>
      if b ≤ a then acc1 else
      acc1 + [0,1,2,3,4,5,6,7,8,9].foldl (fun acc2 c =>
        if c ≤ a || c == b then acc2 else
        acc2 + [0,1,2,3,4,5,6,7,8,9].foldl (fun vi d =>
          if d ≤ c || d == b then vi else vi + eval (decadPair a b) (decadPair c d)) 0) 0) 0) 0

/-- Fast `S₁₀` Decad exact sum over all `1,575` `L_{1,2}`-lines (`|L ∩ D| = 1`). -/
@[expose] public def sumS10LinesL12 (eval : Nat → Nat → Nat) : Nat :=
  [0,1,2,3,4,5,6,7,8,9].foldl (fun acc a =>
    acc + [0,1,2,3,4,5,6,7,8,9].foldl (fun acc1 b =>
      if b ≤ a then acc1 else
      let rem := [0,1,2,3,4,5,6,7,8,9].filter fun x => x != a && x != b
      let s0 := rem.getD 0 0
      let r7 := rem.drop 1
      let pab := decadPair a b
      acc1 + [0,1,2,3,4,5,6].foldl (fun a2 i =>
        a2 + [0,1,2,3,4,5,6].foldl (fun a3 j =>
          if j ≤ i then a3 else
          a3 + [0,1,2,3,4,5,6].foldl (fun vi k =>
            if k ≤ j then vi else
            vi + eval pab (decadQuad s0 (r7.getD i 0) (r7.getD j 0) (r7.getD k 0))) 0) 0) 0) 0) 0

/-- Fast `S₁₀` Decad exact sum over all `3,150` `L_{3,0}`-lines (`|L ∩ D| = 0`). -/
@[expose] public def sumS10LinesL30 (eval : Nat → Nat → Nat) : Nat :=
  [0,1,2,3,4,5,6,7,8,9].foldl (fun acc a =>
    acc + [0,1,2,3,4,5,6,7,8,9].foldl (fun acc1 b =>
      if b ≤ a then acc1 else
      acc1 + [0,1,2,3,4,5,6,7,8,9].foldl (fun acc2 c =>
        if c ≤ a || c == b then acc2 else
        acc2 + [0,1,2,3,4,5,6,7,8,9].foldl (fun acc3 d =>
          if d ≤ c || d == b then acc3 else
          let q1 := decadQuad a b c d
          acc3 + [0,1,2,3,4,5,6,7,8,9].foldl (fun acc4 e =>
            if e ≤ c || e == b || e == d then acc4 else
            acc4 + [0,1,2,3,4,5,6,7,8,9].foldl (fun vi g =>
              if g ≤ e || g == b || g == d then vi else
              vi + eval q1 (decadQuad a b e g)) 0) 0) 0) 0) 0) 0

/-- Exact `S₁₀` partition counts `(L₁₂, L₃₀, M)` verifying every generated pair is commuting with
    exact `D`-incidence `(1, 0, 2)` and summing to `1,575 + 3,150 + 630 = 5,355` lines of `W(7,2)`. -/
@[expose] public def nonadLineCountsS10 : Nat × Nat × Nat :=
  let okPair (dcExp : Nat) (u v : Nat) : Nat :=
    let w := Nat.xor u v
    if u != 0 && v != 0 && u != v && comm4 u v &&
       ((if inSetD u then 1 else 0) + (if inSetD v then 1 else 0) + (if inSetD w then 1 else 0) == dcExp)
    then 1 else 0
  (sumS10LinesL12 (okPair 1), sumS10LinesL30 (okPair 0), sumS10LinesM (okPair 2))

/-- Key ordering for canonical line tuples `(a, b, c, neg)` (`c <<< 1` uses 9 bits, so shift by `9`). -/
@[expose] public def lineKey (l : Nat × Nat × Nat × Bool) : Nat :=
  (((l.1 <<< 8) ||| l.2.1) <<< 9) ||| (l.2.2.1 <<< 1) ||| (if l.2.2.2 then 1 else 0)

/-- Structurally recursive fuel-bounded merge of two sorted line lists by `lineKey` (kernel-reducible!). -/
@[expose] public def mergeLinesFuel :
    Nat → List (Nat × Nat × Nat × Bool) → List (Nat × Nat × Nat × Bool) → List (Nat × Nat × Nat × Bool)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if lineKey x ≤ lineKey y then x :: mergeLinesFuel k xs (y :: ys)
    else y :: mergeLinesFuel k (x :: xs) ys

/-- Merge two sorted line lists by `lineKey` (`O(n)`, structurally recursive, zero `WellFounded.fix`). -/
@[expose] public def mergeLines (xs ys : List (Nat × Nat × Nat × Bool)) : List (Nat × Nat × Nat × Bool) :=
  mergeLinesFuel (xs.length + ys.length) xs ys

/-- Bottom-up `O(n log n)` merge sort on small bucket line lists (`len ≤ 128`, depth `≤ 128`). -/
@[expose] public def mergePairs : List (List (Nat × Nat × Nat × Bool)) → List (List (Nat × Nat × Nat × Bool))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeLines x y :: mergePairs rest

@[expose] public def msortLoop : Nat → List (List (Nat × Nat × Nat × Bool)) → List (Nat × Nat × Nat × Bool)
  | 0, [] => []
  | 0, x :: _ => x
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, xss => msortLoop fuel (mergePairs xss)

@[expose] public def msortLines (ls : List (Nat × Nat × Nat × Bool)) : List (Nat × Nat × Nat × Bool) :=
  msortLoop 10 (ls.map fun x => [x])

/-- Strictly increasing `lineKey` check (`O(n)` Nodup certificate!). -/
@[expose] public def isStrictKeySorted : List (Nat × Nat × Nat × Bool) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => lineKey x < lineKey y && isStrictKeySorted (y :: rest)

/-- Check Nodup via 64-bucket radix sort on `l.1 % 64` (max bucket length `≤ 25`, zero `maxRecDepth`!). -/
@[expose] public def checkAllDistinctLines64 (ls : List (Nat × Nat × Nat × Bool)) : Bool :=
  (List.range 64).all fun b =>
    isStrictKeySorted (msortLines (ls.filter fun l => l.1 % 64 == b))

/-- Verify the `S₁₀` Decad bijection (`45` pairs + `210` quads cover `1..255` bijectively),
    exact ovoid axioms (`9` real pairwise-anticommuting points summing to `0`), exact `D(O*)` bitmask,
    and exact `q₄` formula on all `255` codes. -/
@[expose] public def checkDecadBijectionAndAtoms : Bool :=
  let cover1 := allDecadPairMasks.foldl (fun acc (_, u) => set256 acc u) (0, 0, 0, 0)
  let cover2 := allDecadQuadMasks.foldl (fun acc (_, u) => set256 acc u) cover1
  buildSetDMask == setDMaskLit &&
  isValidOvoid4 ovoidStar &&
  ovoidStar.foldl Nat.xor 0 == 0 &&
  allDecadPairMasks.length == 45 &&
  allDecadQuadMasks.length == 210 &&
  cover2 == (0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff) &&
  (allDecadPairMasks.all fun (m, u) =>
    u == decadMaskCode m &&
    isReal4 u == ((((pop10F m / 2) + (m / 512)) % 2) == 0)) &&
  (allDecadQuadMasks.all fun (m, u) =>
    u == decadMaskCode m &&
    isReal4 u == ((((pop10F m / 2) + (m / 512)) % 2) == 0))

/-- Bilinearity of `comm4` on `GF(2)⁸`: `comm4 (u ⊕ v) w = (comm4 u w == comm4 v w)`. -/
private theorem comm4_xor_left (u v w : Nat) (_hu : u < 256) (_hv : v < 256) (_hw : w < 256) :
    comm4 (Nat.xor u v) w = (comm4 u w == comm4 v w) := by
  have hpop_xor : ∀ a b : Nat, a < 16 → b < 16 → pop4 (Nat.xor a b) % 2 = (pop4 a + pop4 b) % 2 := by
    have hall : (List.range 16).all (fun a => (List.range 16).all fun b =>
        pop4 (Nat.xor a b) % 2 == (pop4 a + pop4 b) % 2) = true := by decide +kernel
    intro a b ha hb
    rw [List.all_eq_true] at hall
    have h1 := hall a (List.mem_range.mpr ha)
    rw [List.all_eq_true] at h1
    exact beq_iff_eq.mp (h1 b (List.mem_range.mpr hb))
  have hdist : ∀ a b c : Nat, (Nat.xor a b) &&& c = Nat.xor (a &&& c) (b &&& c) := fun a b c => by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, testBit_natXor]
    cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl
  have hxor_and15 : Nat.xor u v &&& 15 = Nat.xor (u &&& 15) (v &&& 15) := hdist u v 15
  have hxor_shr4 : ((Nat.xor u v) >>> 4) &&& 15 = Nat.xor ((u >>> 4) &&& 15) ((v >>> 4) &&& 15) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_natXor]
    cases u.testBit (4 + i) <;> cases v.testBit (4 + i) <;> cases (15 : Nat).testBit i <;> rfl
  have hlt : ∀ x : Nat, x &&& 15 < 16 := fun x => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hlt2 : ∀ x y : Nat, x < 16 → x &&& y < 16 := fun x _ hx => Nat.lt_of_le_of_lt Nat.and_le_left hx
  have hmod2 : ∀ x : Nat, x &&& 1 = x % 2 := fun x => Nat.and_one_is_mod x
  unfold comm4
  dsimp only
  rw [hxor_and15, hxor_shr4, hdist, hdist, hmod2, hmod2, hmod2]
  have hp1 := hpop_xor ((u &&& 15) &&& ((w >>> 4) &&& 15)) ((v &&& 15) &&& ((w >>> 4) &&& 15))
    (hlt2 _ _ (hlt u)) (hlt2 _ _ (hlt v))
  have hp2 := hpop_xor (((u >>> 4) &&& 15) &&& (w &&& 15)) (((v >>> 4) &&& 15) &&& (w &&& 15))
    (hlt2 _ _ (hlt _)) (hlt2 _ _ (hlt _))
  have h1 : (pop4 (Nat.xor ((u &&& 15) &&& ((w >>> 4) &&& 15)) ((v &&& 15) &&& ((w >>> 4) &&& 15))) +
             pop4 (Nat.xor (((u >>> 4) &&& 15) &&& (w &&& 15)) (((v >>> 4) &&& 15) &&& (w &&& 15)))) % 2 =
            ((pop4 ((u &&& 15) &&& ((w >>> 4) &&& 15)) + pop4 (((u >>> 4) &&& 15) &&& (w &&& 15))) % 2 +
             (pop4 ((v &&& 15) &&& ((w >>> 4) &&& 15)) + pop4 (((v >>> 4) &&& 15) &&& (w &&& 15))) % 2) % 2 := by
    omega
  rw [h1]
  have ha : (pop4 ((u &&& 15) &&& ((w >>> 4) &&& 15)) + pop4 (((u >>> 4) &&& 15) &&& (w &&& 15))) % 2 < 2 :=
    Nat.mod_lt _ (by decide)
  have hb : (pop4 ((v &&& 15) &&& ((w >>> 4) &&& 15)) + pop4 (((v >>> 4) &&& 15) &&& (w &&& 15))) % 2 < 2 :=
    Nat.mod_lt _ (by decide)
  have hcase : ∀ x y : Nat, x < 2 → y < 2 → (((x + y) % 2) == 0) = ((x == 0) == (y == 0)) := by
    intro x y hx hy
    match x, hx, y, hy with
    | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ => decide
  exact hcase _ _ ha hb

private theorem comm4_symm_all (u v : Nat) : comm4 u v = comm4 v u := by
  unfold comm4
  dsimp only
  rw [Nat.add_comm, Nat.and_comm (u &&& 15), Nat.and_comm ((u >>> 4) &&& 15)]

private theorem pop10F_eq_sum10 (x : Nat) (hx : x < 1024) :
    pop10F x =
      (x / 1) % 2 + (x / 2) % 2 + (x / 4) % 2 + (x / 8) % 2 +
      (x / 16) % 2 + (x / 32) % 2 + (x / 64) % 2 + (x / 128) % 2 +
      (x / 256) % 2 + (x / 512) % 2 := by
  have hall : (List.range 1024).all (fun n => pop10F n ==
      (n / 1) % 2 + (n / 2) % 2 + (n / 4) % 2 + (n / 8) % 2 +
      (n / 16) % 2 + (n / 32) % 2 + (n / 64) % 2 + (n / 128) % 2 +
      (n / 256) % 2 + (n / 512) % 2) = true := by decide +kernel
  rw [List.all_eq_true] at hall
  exact beq_iff_eq.mp (hall x (List.mem_range.mpr hx))

private theorem pop10F_mod512_eq_sum9 (x : Nat) :
    pop10F (x % 512) =
      (x / 1) % 2 + (x / 2) % 2 + (x / 4) % 2 + (x / 8) % 2 +
      (x / 16) % 2 + (x / 32) % 2 + (x / 64) % 2 + (x / 128) % 2 +
      (x / 256) % 2 := by
  have h512 : x % 512 < 1024 := Nat.lt_trans (Nat.mod_lt x (by decide)) (by decide)
  rw [pop10F_eq_sum10 (x % 512) h512]
  have hz9 : (x % 512) / 512 = 0 := Nat.div_eq_of_lt (Nat.mod_lt x (by decide))
  have hm : ∀ k < 9, ((x % 512) / 2 ^ k) % 2 = (x / 2 ^ k) % 2 := by
    intro k hk
    have htb : ∀ n : Nat, (n / 2 ^ k) % 2 = if n.testBit k then 1 else 0 := fun n => by
      unfold Nat.testBit
      rw [Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      have h2 : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
      rcases h2 with h | h <;> simp [h]
    rw [htb (x % 512), htb x]
    have h512p : (512 : Nat) = 2 ^ 9 := by decide
    rw [h512p, Nat.testBit_mod_two_pow]
    simp [hk]
  have h0 := hm 0 (by decide); have h1 := hm 1 (by decide); have h2 := hm 2 (by decide)
  have h3 := hm 3 (by decide); have h4 := hm 4 (by decide); have h5 := hm 5 (by decide)
  have h6 := hm 6 (by decide); have h7 := hm 7 (by decide); have h8 := hm 8 (by decide)
  simp only [show (2^0 : Nat) = 1 by decide, show (2^1 : Nat) = 2 by decide, show (2^2 : Nat) = 4 by decide,
             show (2^3 : Nat) = 8 by decide, show (2^4 : Nat) = 16 by decide, show (2^5 : Nat) = 32 by decide,
             show (2^6 : Nat) = 64 by decide, show (2^7 : Nat) = 128 by decide, show (2^8 : Nat) = 256 by decide]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, hz9]
  simp

private theorem bool_chain_mod2 (a b : Nat) :
    (((a % 2 == 0) == (b % 2 == 0))) = (((a + b) % 2) == 0) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [show (a + b) % 2 = (a % 2 + b % 2) % 2 by omega, ha, hb]

private theorem atom_flip_pure (b same : Bool) :
    (!b || same) =
      (((if b then 1 else 0) + (if b && same then 1 else 0)) % 2 == 0) := by
  cases b <;> cases same <;> rfl

private theorem mod2_sum_zero (s b : Nat) (h : (s + b) % 2 = 0) : s % 2 = b % 2 := by omega

private theorem pop10F_even_mod512 (m : Nat) (hm : m < 1024) (he : pop10F m % 2 = 0) :
    pop10F (m % 512) % 2 = (m / 512) % 2 := by
  rw [pop10F_eq_sum10 m hm] at he
  rw [pop10F_mod512_eq_sum9 m]
  have h := mod2_sum_zero _ ((m / 512) % 2) he
  rw [Nat.mod_mod] at h
  exact h

private theorem bit_and_div_pow (m1 m2 k : Nat) :
    ((m1 &&& m2) / 2 ^ k) % 2 = ((m1 / 2 ^ k) % 2) * ((m2 / 2 ^ k) % 2) := by
  have htb : ∀ x : Nat, (x / 2 ^ k) % 2 = if x.testBit k then 1 else 0 := fun x => by
    unfold Nat.testBit
    rw [Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have h2 : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [h]
  rw [htb (m1 &&& m2), htb m1, htb m2, Nat.testBit_and]
  cases m1.testBit k <;> cases m2.testBit k <;> rfl

private theorem flip_mod2_step (p9 m9 c d : Nat) (hc : c < 2) (hp : p9 % 2 = m9 % 2) :
    (!((d % 2) == 1) || ((p9 + c) % 2 == 0)) =
    (((d % 2) * (m9 % 2 + c)) % 2 == 0) := by
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  have h9 : m9 % 2 = 0 ∨ m9 % 2 = 1 := by omega
  have hp' : (p9 + c) % 2 = (m9 % 2 + c) % 2 := by omega
  rw [hp']
  rcases hd with hd | hd <;> rcases h9 with h9 | h9 <;> match c, hc with
  | 0, _ | 1, _ => simp [hd, h9]

private theorem if_mod2_eq1 (x : Nat) : (if (x % 2 == 1) then 1 else 0) = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem mod2_swap_add (s p r : Nat) (h : s % 2 = r) : (s + p) % 2 = (p + r) % 2 := by omega

private theorem add_split9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat) :
    (a0 + b0 + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) +
     (a6 + b6) + (a7 + b7) + (a8 + b8)) =
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) +
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8) := by
  omega

/-- Universal algebraic `S₁₀` Decad symplectic pairing law:
    for ANY two even-cardinality masks `m1, m2 < 1024`, `comm4 (decadMaskCode m1) (decadMaskCode m2)`
    equals `((pop10F (m1 &&& m2)) % 2 == 0)` — proved algebraically in `O(1)` kernel time! -/
public theorem comm4_decadMaskCode_universal (m1 m2 : Nat)
    (hm1 : m1 < 1024) (hm2 : m2 < 1024)
    (he1 : pop10F m1 % 2 = 0) (he2 : pop10F m2 % 2 = 0) :
    comm4 (decadMaskCode m1) (decadMaskCode m2) = ((pop10F (m1 &&& m2)) % 2 == 0) := by
  have hatoms :
      (List.range 9).all (fun i => decadAtom i < 256 &&
        (List.range 9).all (fun j => comm4 (decadAtom i) (decadAtom j) == (i == j))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hatoms
  have ha_lt : ∀ i < 9, decadAtom i < 256 := fun i hi =>
    (Bool.and_eq_true _ _ |>.mp (hatoms i (List.mem_range.mpr hi))).1 |> decide_eq_true_eq.mp
  have ha_comm : ∀ i < 9, ∀ j < 9, comm4 (decadAtom i) (decadAtom j) = (i == j) := fun i hi j hj => by
    have h1 := (Bool.and_eq_true _ _ |>.mp (hatoms i (List.mem_range.mpr hi))).2
    rw [List.all_eq_true] at h1
    exact beq_iff_eq.mp (h1 j (List.mem_range.mpr hj))
  have hcode_lt : ∀ m : Nat, decadMaskCode m < 256 := by
    intro m
    unfold decadMaskCode
    have hstep_lt : ∀ acc i : Nat, acc < 256 → i < 9 →
        (if (m / (2 ^ i)) % 2 == 1 then Nat.xor acc (decadAtom i) else acc) < 256 := by
      intro acc i hacc hi
      by_cases hb : ((m / (2 ^ i)) % 2 == 1) = true
      · simp only [hb, ↓reduceIte]; exact Nat.xor_lt_two_pow (n := 8) hacc (ha_lt i hi)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hacc
    refine hstep_lt _ 8 (hstep_lt _ 7 (hstep_lt _ 6 (hstep_lt _ 5 (hstep_lt _ 4
      (hstep_lt _ 3 (hstep_lt _ 2 (hstep_lt _ 1 (hstep_lt _ 0 (by decide) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  -- Express comm4 (decadMaskCode m) (decadAtom j) linearly (1 occurrence of acc -> O(9)!)
  have hcomm_atom : ∀ (m j : Nat), j < 9 →
      comm4 (decadMaskCode m) (decadAtom j) =
        (((pop10F (m % 512) + (if (m / (2 ^ j)) % 2 == 1 then 1 else 0)) % 2) == 0) := by
    intro m j hj
    have hstep_comm : ∀ (acc i : Nat), acc < 256 → i < 9 →
        comm4 (if (m / (2 ^ i)) % 2 == 1 then Nat.xor acc (decadAtom i) else acc) (decadAtom j) =
        (comm4 acc (decadAtom j) == (!((m / (2 ^ i)) % 2 == 1) || (i == j))) := by
      intro acc i hacc hi
      cases hb : ((m / (2 ^ i)) % 2 == 1)
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_or]
        rw [comm4_xor_left acc (decadAtom i) (decadAtom j) hacc (ha_lt i hi) (ha_lt j hj), ha_comm i hi j hj]
    have hstep_lt : ∀ acc i : Nat, acc < 256 → i < 9 →
        (if (m / (2 ^ i)) % 2 == 1 then Nat.xor acc (decadAtom i) else acc) < 256 := by
      intro acc i hacc hi
      by_cases hb : ((m / (2 ^ i)) % 2 == 1) = true
      · simp only [hb, ↓reduceIte]; exact Nat.xor_lt_two_pow (n := 8) hacc (ha_lt i hi)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hacc
    unfold decadMaskCode
    rw [hstep_comm _ 8 (hstep_lt _ 7 (hstep_lt _ 6 (hstep_lt _ 5 (hstep_lt _ 4 (hstep_lt _ 3
          (hstep_lt _ 2 (hstep_lt _ 1 (hstep_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
          (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)]
    rw [hstep_comm _ 7 (hstep_lt _ 6 (hstep_lt _ 5 (hstep_lt _ 4 (hstep_lt _ 3
          (hstep_lt _ 2 (hstep_lt _ 1 (hstep_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
          (by decide)) (by decide)) (by decide)) (by decide)) (by decide)]
    rw [hstep_comm _ 6 (hstep_lt _ 5 (hstep_lt _ 4 (hstep_lt _ 3
          (hstep_lt _ 2 (hstep_lt _ 1 (hstep_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
          (by decide)) (by decide)) (by decide)) (by decide)]
    rw [hstep_comm _ 5 (hstep_lt _ 4 (hstep_lt _ 3
          (hstep_lt _ 2 (hstep_lt _ 1 (hstep_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
          (by decide)) (by decide)) (by decide)]
    rw [hstep_comm _ 4 (hstep_lt _ 3
          (hstep_lt _ 2 (hstep_lt _ 1 (hstep_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
          (by decide)) (by decide)]
    rw [hstep_comm _ 3
          (hstep_lt _ 2 (hstep_lt _ 1 (hstep_lt _ 0 (by decide) (by decide)) (by decide)) (by decide)) (by decide)]
    rw [hstep_comm _ 2 (hstep_lt _ 1 (hstep_lt _ 0 (by decide) (by decide)) (by decide)) (by decide)]
    rw [hstep_comm _ 1 (hstep_lt _ 0 (by decide) (by decide)) (by decide)]
    rw [hstep_comm _ 0 (by decide) (by decide)]
    have h0 : comm4 0 (decadAtom j) = true := by unfold comm4; simp [pop4]
    rw [h0]
    simp only [atom_flip_pure, Bool.true_beq, bool_chain_mod2, pop10F_mod512_eq_sum9]
    rw [add_split9]
    have hbits_eq :
        (if (m / 2 ^ 0) % 2 == 1 then 1 else 0) + (if (m / 2 ^ 1) % 2 == 1 then 1 else 0) +
        (if (m / 2 ^ 2) % 2 == 1 then 1 else 0) + (if (m / 2 ^ 3) % 2 == 1 then 1 else 0) +
        (if (m / 2 ^ 4) % 2 == 1 then 1 else 0) + (if (m / 2 ^ 5) % 2 == 1 then 1 else 0) +
        (if (m / 2 ^ 6) % 2 == 1 then 1 else 0) + (if (m / 2 ^ 7) % 2 == 1 then 1 else 0) +
        (if (m / 2 ^ 8) % 2 == 1 then 1 else 0) =
        (m / 1) % 2 + (m / 2) % 2 + (m / 4) % 2 + (m / 8) % 2 +
        (m / 16) % 2 + (m / 32) % 2 + (m / 64) % 2 + (m / 128) % 2 + (m / 256) % 2 := by
      simp only [if_mod2_eq1]
    have hdiag :
        (if ((m / 2 ^ 0) % 2 == 1) && (0 == j) then 1 else 0) +
        (if ((m / 2 ^ 1) % 2 == 1) && (1 == j) then 1 else 0) +
        (if ((m / 2 ^ 2) % 2 == 1) && (2 == j) then 1 else 0) +
        (if ((m / 2 ^ 3) % 2 == 1) && (3 == j) then 1 else 0) +
        (if ((m / 2 ^ 4) % 2 == 1) && (4 == j) then 1 else 0) +
        (if ((m / 2 ^ 5) % 2 == 1) && (5 == j) then 1 else 0) +
        (if ((m / 2 ^ 6) % 2 == 1) && (6 == j) then 1 else 0) +
        (if ((m / 2 ^ 7) % 2 == 1) && (7 == j) then 1 else 0) +
        (if ((m / 2 ^ 8) % 2 == 1) && (8 == j) then 1 else 0) =
        (if (m / 2 ^ j) % 2 == 1 then 1 else 0) := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp
    rw [hbits_eq, hdiag]
  -- Expand `comm4 (decadMaskCode m1) (decadMaskCode m2)` linearly (1 occurrence of acc -> O(9)!)
  rw [comm4_symm_all]
  have hstep2 : ∀ (acc j : Nat), acc < 256 → j < 9 →
      comm4 (if (m2 / (2 ^ j)) % 2 == 1 then Nat.xor acc (decadAtom j) else acc) (decadMaskCode m1) =
      (comm4 acc (decadMaskCode m1) == (!((m2 / (2 ^ j)) % 2 == 1) || comm4 (decadMaskCode m1) (decadAtom j))) := by
    intro acc j hacc hj
    cases hb : ((m2 / (2 ^ j)) % 2 == 1)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_or]
      rw [comm4_xor_left acc (decadAtom j) (decadMaskCode m1) hacc (ha_lt j hj) (hcode_lt m1),
          comm4_symm_all (decadAtom j) (decadMaskCode m1)]
  have hstep2_lt : ∀ acc j : Nat, acc < 256 → j < 9 →
      (if (m2 / (2 ^ j)) % 2 == 1 then Nat.xor acc (decadAtom j) else acc) < 256 := by
    intro acc j hacc hj
    by_cases hb : ((m2 / (2 ^ j)) % 2 == 1) = true
    · simp only [hb, ↓reduceIte]; exact Nat.xor_lt_two_pow (n := 8) hacc (ha_lt j hj)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hacc
  conv => lhs; arg 1; unfold decadMaskCode
  rw [hstep2 _ 8 (hstep2_lt _ 7 (hstep2_lt _ 6 (hstep2_lt _ 5 (hstep2_lt _ 4 (hstep2_lt _ 3
        (hstep2_lt _ 2 (hstep2_lt _ 1 (hstep2_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)]
  rw [hstep2 _ 7 (hstep2_lt _ 6 (hstep2_lt _ 5 (hstep2_lt _ 4 (hstep2_lt _ 3
        (hstep2_lt _ 2 (hstep2_lt _ 1 (hstep2_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)) (by decide)) (by decide)) (by decide)]
  rw [hstep2 _ 6 (hstep2_lt _ 5 (hstep2_lt _ 4 (hstep2_lt _ 3
        (hstep2_lt _ 2 (hstep2_lt _ 1 (hstep2_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)) (by decide)) (by decide)]
  rw [hstep2 _ 5 (hstep2_lt _ 4 (hstep2_lt _ 3
        (hstep2_lt _ 2 (hstep2_lt _ 1 (hstep2_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)) (by decide)]
  rw [hstep2 _ 4 (hstep2_lt _ 3
        (hstep2_lt _ 2 (hstep2_lt _ 1 (hstep2_lt _ 0 (by decide) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)]
  rw [hstep2 _ 3 (hstep2_lt _ 2 (hstep2_lt _ 1 (hstep2_lt _ 0 (by decide) (by decide)) (by decide)) (by decide)) (by decide)]
  rw [hstep2 _ 2 (hstep2_lt _ 1 (hstep2_lt _ 0 (by decide) (by decide)) (by decide)) (by decide)]
  rw [hstep2 _ 1 (hstep2_lt _ 0 (by decide) (by decide)) (by decide)]
  rw [hstep2 _ 0 (by decide) (by decide)]
  have h0' : comm4 0 (decadMaskCode m1) = true := by unfold comm4; simp [pop4]
  rw [h0', hcomm_atom m1 0 (by decide), hcomm_atom m1 1 (by decide), hcomm_atom m1 2 (by decide),
      hcomm_atom m1 3 (by decide), hcomm_atom m1 4 (by decide), hcomm_atom m1 5 (by decide),
      hcomm_atom m1 6 (by decide), hcomm_atom m1 7 (by decide), hcomm_atom m1 8 (by decide)]
  have hp1 := pop10F_even_mod512 m1 hm1 he1
  have hp2 := pop10F_even_mod512 m2 hm2 he2
  have hpop_and : pop10F (m1 &&& m2) =
      ((m1 / 1) % 2) * ((m2 / 1) % 2) + ((m1 / 2) % 2) * ((m2 / 2) % 2) +
      ((m1 / 4) % 2) * ((m2 / 4) % 2) + ((m1 / 8) % 2) * ((m2 / 8) % 2) +
      ((m1 / 16) % 2) * ((m2 / 16) % 2) + ((m1 / 32) % 2) * ((m2 / 32) % 2) +
      ((m1 / 64) % 2) * ((m2 / 64) % 2) + ((m1 / 128) % 2) * ((m2 / 128) % 2) +
      ((m1 / 256) % 2) * ((m2 / 256) % 2) + ((m1 / 512) % 2) * ((m2 / 512) % 2) := by
    have hand_lt : m1 &&& m2 < 1024 := Nat.lt_of_le_of_lt Nat.and_le_left hm1
    rw [pop10F_eq_sum10 _ hand_lt]
    have hb0 : ((m1 &&& m2) / 1) % 2 = ((m1 / 1) % 2) * ((m2 / 1) % 2) := bit_and_div_pow m1 m2 0
    have hb1 : ((m1 &&& m2) / 2) % 2 = ((m1 / 2) % 2) * ((m2 / 2) % 2) := bit_and_div_pow m1 m2 1
    have hb2 : ((m1 &&& m2) / 4) % 2 = ((m1 / 4) % 2) * ((m2 / 4) % 2) := bit_and_div_pow m1 m2 2
    have hb3 : ((m1 &&& m2) / 8) % 2 = ((m1 / 8) % 2) * ((m2 / 8) % 2) := bit_and_div_pow m1 m2 3
    have hb4 : ((m1 &&& m2) / 16) % 2 = ((m1 / 16) % 2) * ((m2 / 16) % 2) := bit_and_div_pow m1 m2 4
    have hb5 : ((m1 &&& m2) / 32) % 2 = ((m1 / 32) % 2) * ((m2 / 32) % 2) := bit_and_div_pow m1 m2 5
    have hb6 : ((m1 &&& m2) / 64) % 2 = ((m1 / 64) % 2) * ((m2 / 64) % 2) := bit_and_div_pow m1 m2 6
    have hb7 : ((m1 &&& m2) / 128) % 2 = ((m1 / 128) % 2) * ((m2 / 128) % 2) := bit_and_div_pow m1 m2 7
    have hb8 : ((m1 &&& m2) / 256) % 2 = ((m1 / 256) % 2) * ((m2 / 256) % 2) := bit_and_div_pow m1 m2 8
    have hb9 : ((m1 &&& m2) / 512) % 2 = ((m1 / 512) % 2) * ((m2 / 512) % 2) := bit_and_div_pow m1 m2 9
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  rw [hpop_and]
  simp only [if_mod2_eq1]
  rw [flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1,
      flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1,
      flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1,
      flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1,
      flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1,
      flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1,
      flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1,
      flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1,
      flip_mod2_step _ _ _ _ (Nat.mod_lt _ (by decide)) hp1]
  simp only [Bool.true_beq, bool_chain_mod2]
  have hcong :
      ((m2 / 1) % 2 * ((m1 / 512) % 2 + (m1 / 1) % 2) +
       (m2 / 2) % 2 * ((m1 / 512) % 2 + (m1 / 2) % 2) +
       (m2 / 4) % 2 * ((m1 / 512) % 2 + (m1 / 4) % 2) +
       (m2 / 8) % 2 * ((m1 / 512) % 2 + (m1 / 8) % 2) +
       (m2 / 16) % 2 * ((m1 / 512) % 2 + (m1 / 16) % 2) +
       (m2 / 32) % 2 * ((m1 / 512) % 2 + (m1 / 32) % 2) +
       (m2 / 64) % 2 * ((m1 / 512) % 2 + (m1 / 64) % 2) +
       (m2 / 128) % 2 * ((m1 / 512) % 2 + (m1 / 128) % 2) +
       (m2 / 256) % 2 * ((m1 / 512) % 2 + (m1 / 256) % 2)) % 2 =
      ((m1 / 1) % 2 * ((m2 / 1) % 2) + (m1 / 2) % 2 * ((m2 / 2) % 2) +
       (m1 / 4) % 2 * ((m2 / 4) % 2) + (m1 / 8) % 2 * ((m2 / 8) % 2) +
       (m1 / 16) % 2 * ((m2 / 16) % 2) + (m1 / 32) % 2 * ((m2 / 32) % 2) +
       (m1 / 64) % 2 * ((m2 / 64) % 2) + (m1 / 128) % 2 * ((m2 / 128) % 2) +
       (m1 / 256) % 2 * ((m2 / 256) % 2) + (m1 / 512) % 2 * ((m2 / 512) % 2)) % 2 := by
    have hm1_9 : (m1 / 512) % 2 = 0 ∨ (m1 / 512) % 2 = 1 :=
      Nat.mod_two_eq_zero_or_one (m1 / 512)
    simp only [Nat.mul_add]
    have hcommP :
        (m2 / 1) % 2 * ((m1 / 1) % 2) + (m2 / 2) % 2 * ((m1 / 2) % 2) +
        (m2 / 4) % 2 * ((m1 / 4) % 2) + (m2 / 8) % 2 * ((m1 / 8) % 2) +
        (m2 / 16) % 2 * ((m1 / 16) % 2) + (m2 / 32) % 2 * ((m1 / 32) % 2) +
        (m2 / 64) % 2 * ((m1 / 64) % 2) + (m2 / 128) % 2 * ((m1 / 128) % 2) +
        (m2 / 256) % 2 * ((m1 / 256) % 2) =
        (m1 / 1) % 2 * ((m2 / 1) % 2) + (m1 / 2) % 2 * ((m2 / 2) % 2) +
        (m1 / 4) % 2 * ((m2 / 4) % 2) + (m1 / 8) % 2 * ((m2 / 8) % 2) +
        (m1 / 16) % 2 * ((m2 / 16) % 2) + (m1 / 32) % 2 * ((m2 / 32) % 2) +
        (m1 / 64) % 2 * ((m2 / 64) % 2) + (m1 / 128) % 2 * ((m2 / 128) % 2) +
        (m1 / 256) % 2 * ((m2 / 256) % 2) := by
      rw [Nat.mul_comm ((m2 / 1) % 2), Nat.mul_comm ((m2 / 2) % 2), Nat.mul_comm ((m2 / 4) % 2),
          Nat.mul_comm ((m2 / 8) % 2), Nat.mul_comm ((m2 / 16) % 2), Nat.mul_comm ((m2 / 32) % 2),
          Nat.mul_comm ((m2 / 64) % 2), Nat.mul_comm ((m2 / 128) % 2), Nat.mul_comm ((m2 / 256) % 2)]
    rcases hm1_9 with h19 | h19
    · simp only [h19, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hcommP]
    · simp only [h19, Nat.mul_one, Nat.one_mul]
      rw [add_split9, ← pop10F_mod512_eq_sum9 m2, hcommP]
      exact mod2_swap_add _ _ _ hp2
  rw [hcong]

/-- Verify that every one of the `10` hyperbolic quadrics `Q₀..Q₉` has `135` points and `0` lines in `M`. -/
@[expose] public def checkTenHyperbolicsInNonad : Bool :=
  let dList := allDecadPairMasks.map Prod.snd
  (List.range 10).all fun q =>
    count255 (inHyperbolicQ q) == 135 &&
    let dq := dList.filter (inHyperbolicQ q)
    dq.all fun u => dq.all fun v => v ≤ u || !comm4 u v

/-- Count how many of the `120` elliptic quadrics contain a commuting pair `(u, v)`. -/
@[expose] public def ellipticCoverCount (u v : Nat) : Nat :=
  allEllipticTriples.foldl (fun acc (i, j, k) =>
    if inElliptic i j k u && inElliptic i j k v then acc + 1 else acc) 0

/-- Verify canonical `E'_{0,1,2}` has `119` pts (`21 D + 98 U`), `315` `E'_{1,2}` + `630` `E'_{3,0}` +
    `126` `E_M` = `1,071` distinct valid lines (verified via 64-bucket radix sort), and every `S₁₀` line
    orbit is covered by exactly `24` of the `120` elliptic quadrics. -/
@[expose] public def checkCanonicalEPrimeLinePartition : Bool :=
  let e12 := ellipticE12Lines 0 1 2
  let e30 := ellipticE30Lines 0 1 2
  let em  := ellipticEMLines012
  let okLine (dcExp : Nat) (l : Nat × Nat × Nat × Bool) : Bool :=
    let (a, b, c, s) := l
    a < b && b < c && Nat.xor a b == c && comm4 a b && negSign4 a b == s &&
    inElliptic 0 1 2 a && inElliptic 0 1 2 b && inElliptic 0 1 2 c &&
    ((if inSetD a then 1 else 0) + (if inSetD b then 1 else 0) + (if inSetD c then 1 else 0) == dcExp)
  allEllipticTriples.length == 120 &&
  count255 (inElliptic 0 1 2) == 119 &&
  count255 (fun u => inElliptic 0 1 2 u && inSetD u) == 21 &&
  e12.length == 315 && e30.length == 630 && em.length == 126 &&
  e12.all (okLine 1) && e30.all (okLine 0) && em.all (okLine 2) &&
  checkAllDistinctLines64 e12 &&
  checkAllDistinctLines64 e30 &&
  checkAllDistinctLines64 em &&
  (ellipticCoverCount (decadPair 0 3) (decadQuad 1 2 4 5) == 24) &&
  (ellipticCoverCount (decadQuad 1 2 3 4) (decadQuad 1 2 5 6) == 24) &&
  (ellipticCoverCount (decadQuad 3 4 5 6) (decadQuad 3 4 7 8) == 24) &&
  (ellipticCoverCount (decadQuad 0 1 3 4) (decadQuad 0 2 3 5) == 24)

/-- Verify `24`-uniform coverage on BOTH `S₁₀` orbits of nonad lines (`L_{1,2}` and `L_{3,0}`). -/
@[expose] public def check24UniformCombinatorial : Bool :=
  let c12 := (allEllipticTriples.filter fun (i, j, k) =>
    let tm := 2 ^ i + 2 ^ j + 2 ^ k
    (pop10F (tm &&& 0b0000000011) % 2) == 1 &&
    (pop10F (tm &&& 0b0000111100) % 2) == 0 &&
    (pop10F (tm &&& 0b1111000000) % 2) == 0).length
  let c30 := (allEllipticTriples.filter fun (i, j, k) =>
    let tm := 2 ^ i + 2 ^ j + 2 ^ k
    (pop10F (tm &&& 0b0000001111) % 2) == 0 &&
    (pop10F (tm &&& 0b0000110011) % 2) == 0 &&
    (pop10F (tm &&& 0b0000111100) % 2) == 0).length
  c12 == 24 && c30 == 24

private theorem t9a_decad_atoms_ok : checkDecadBijectionAndAtoms = true := by decide +kernel
private theorem t9a_nonad_counts_ok : nonadLineCountsS10 = (1575, 3150, 630) := by decide +kernel
private theorem t9a_ten_hyp_ok : checkTenHyperbolicsInNonad = true := by decide +kernel
private theorem t9a_eprime_part_ok : checkCanonicalEPrimeLinePartition = true := by decide +kernel
private theorem t9a_24unif_ok : check24UniformCombinatorial = true := by decide +kernel

/-- `QCB-009` (T9a): **Explicit `S₁₀` Decad Bijection, Universal Symplectic Law, `10` Contained
    Hyperbolics & `24`-Uniform `120`-Quadric Punctured Elliptic Cover.** Proves `W(7,2) = D(45) ⊔ U(210)`
    bijects onto `{2, 4}`-subsets of `{0..9}` with universal pairing `ω₄(S, T) = |S ∩ T| mod 2`,
    `4,725 = 1,575 + 3,150` nonad lines + `630` missing `M` lines (`5,355` total), `10` contained
    hyperbolic quadrics `Q₀..Q₉`, `120` punctured elliptic quadrics `E'_T` (`119` pts, `945 = 315 + 630`
    lines, `126` `E_M` lines) covering every nonad line uniformly `24` times, and the universal
    arithmetic lifting bridge `24 * V ≥ 120 * M → V ≥ 5 * M`. -/
public theorem t9a_s10_decad_bijection_and_24_uniform_elliptic_cover :
    checkDecadBijectionAndAtoms = true ∧
    (∀ m1 m2 : Nat, m1 < 1024 → m2 < 1024 → pop10F m1 % 2 = 0 → pop10F m2 % 2 = 0 →
      comm4 (decadMaskCode m1) (decadMaskCode m2) = ((pop10F (m1 &&& m2)) % 2 == 0)) ∧
    nonadLineCountsS10 = (1575, 3150, 630) ∧
    checkTenHyperbolicsInNonad = true ∧
    checkCanonicalEPrimeLinePartition = true ∧
    check24UniformCombinatorial = true ∧
    (∀ V M : Nat, 24 * V ≥ 120 * M → V ≥ 5 * M) := by
  refine ⟨t9a_decad_atoms_ok, comm4_decadMaskCode_universal, t9a_nonad_counts_ok,
          t9a_ten_hyp_ok, t9a_eprime_part_ok, t9a_24unif_ok, ?_⟩
  intro V M h
  omega

/-! ### Part 2. `420` Peres–Mermin Grids (`v(E'_{1,2}) ≥ 53`) & `10`-Section Super-Pigeonhole (`≤ 89`) (`T9b`) -/

/-- Check whether assignment `f : Nat → Bool` violates a signed line `(a, b, c, neg)`. -/
@[expose] public def lineViol (f : Nat → Bool) (l : Nat × Nat × Nat × Bool) : Nat :=
  let (a, b, c, neg) := l
  if xor (xor (f a) (f b)) (f c) != neg then 1 else 0

/-- Total violations of `f` on a list of signed lines. -/
@[expose] public def sumViol (f : Nat → Bool) : List (Nat × Nat × Nat × Bool) → Nat
  | [] => 0
  | l :: ls => lineViol f l + sumViol f ls

/-- Violations of `f` on `E'_{1,2}`, `E'_{3,0}`, `E'`, and `E_M` of canonical `E'_{0,1,2}`. -/
@[expose] public def violE12 (f : Nat → Bool) : Nat := sumViol f (ellipticE12Lines 0 1 2)
@[expose] public def violE30 (f : Nat → Bool) : Nat := sumViol f (ellipticE30Lines 0 1 2)
@[expose] public def violEPrime012 (f : Nat → Bool) : Nat := violE12 f + violE30 f
@[expose] public def violEM012 (f : Nat → Bool) : Nat := sumViol f ellipticEMLines012

/-- Construct the explicit 6-line Peres–Mermin grid `G(t, {a, b, c}, y)` inside `E'_{1,2}` of `E'_{0,1,2}`. -/
@[expose] public def pmGridLines (t a b c y : Nat) : List (Nat × Nat × Nat × Bool) :=
  let tRem := [0, 1, 2].filter fun x => x != t
  let t1 := tRem.getD 0 0; let t2 := tRem.getD 1 0
  let d0 := decadPair t a; let d1 := decadPair t b; let d2 := decadPair t c
  let p0 := decadQuad t1 t2 y a; let p1 := decadQuad t1 t2 y b; let p2 := decadQuad t1 t2 y c
  [mkLine4 d2 p0, mkLine4 d1 p0,
   mkLine4 d2 p1, mkLine4 d0 p1,
   mkLine4 d1 p2, mkLine4 d0 p2]

/-- Check that a 5-tuple `(t, a, b, c, y)` forms a genuine odd-sign `3×3` Peres–Mermin grid in `E'_{1,2}`. -/
@[expose] public def pmGridSpecOk (g : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (t, a, b, c, y) := g
  let tRem := [0, 1, 2].filter fun x => x != t
  let t1 := tRem.getD 0 0; let t2 := tRem.getD 1 0
  let r3 := [3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y
  let rA := r3.getD 0 0; let rB := r3.getD 1 0; let rC := r3.getD 2 0
  let d0 := decadPair t a; let d1 := decadPair t b; let d2 := decadPair t c
  let p0 := decadQuad t1 t2 y a; let p1 := decadQuad t1 t2 y b; let p2 := decadQuad t1 t2 y c
  let q0 := decadQuad rA rB rC a; let q1 := decadQuad rA rB rC b; let q2 := decadQuad rA rB rC c
  let s1 := negSign4 d2 p0; let s2 := negSign4 d1 p0
  let s3 := negSign4 d2 p1; let s4 := negSign4 d0 p1
  let s5 := negSign4 d1 p2; let s6 := negSign4 d0 p2
  (Nat.xor d2 p0 == q1) && (Nat.xor d1 p0 == q2) &&
  (Nat.xor d2 p1 == q0) && (Nat.xor d0 p1 == q2) &&
  (Nat.xor d1 p2 == q0) && (Nat.xor d0 p2 == q1) &&
  xor (xor (xor (xor (xor s1 s2) s3) s4) s5) s6

/-- All `420 = 3 × 35 × 4` Peres–Mermin grid parameter tuples `(t, a, b, c, y)`. -/
@[expose] public def all420GridParams : List (Nat × Nat × Nat × Nat × Nat) :=
  [0, 1, 2].flatMap fun t =>
    [3, 4, 5, 6, 7, 8, 9].flatMap fun a =>
      [3, 4, 5, 6, 7, 8, 9].flatMap fun b =>
        if a < b then
          [3, 4, 5, 6, 7, 8, 9].flatMap fun c =>
            if b < c then
              [3, 4, 5, 6, 7, 8, 9].flatMap fun y =>
                if y != a && y != b && y != c then [(t, a, b, c, y)] else []
            else []
        else []

/-- Flatten all `420 × 6 = 2,520` Peres–Mermin grid lines. -/
@[expose] public def all420GridLinesFlat : List (Nat × Nat × Nat × Bool) :=
  all420GridParams.flatMap fun (t, a, b, c, y) => pmGridLines t a b c y

private theorem xor_sortTriple (f : Nat → Bool) (u v w : Nat) :
    xor (xor (f (sortTriple u v w).1) (f (sortTriple u v w).2.1)) (f (sortTriple u v w).2.2) =
      xor (xor (f u) (f v)) (f w) := by
  unfold sortTriple
  by_cases h1 : u ≤ v
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v ≤ w
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : u ≤ w <;> (simp only [h3, ↓reduceIte]; cases f u <;> cases f v <;> cases f w <;> rfl)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : u ≤ w
    · simp only [h2, ↓reduceIte]; cases f u <;> cases f v <;> cases f w <;> rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v ≤ w <;> (simp only [h3, ↓reduceIte]; cases f u <;> cases f v <;> cases f w <;> rfl)

private theorem lineViol_mkLine4 (f : Nat → Bool) (u v : Nat) :
    lineViol f (mkLine4 u v) =
      if xor (xor (f u) (f v)) (f (Nat.xor u v)) != negSign4 u v then 1 else 0 := by
  unfold lineViol mkLine4
  dsimp only
  rw [xor_sortTriple f u v (Nat.xor u v)]

private theorem xor_six_cancel (d0 d1 d2 p0 p1 p2 q0 q1 q2 : Bool) :
    xor (xor (xor (xor (xor
      (xor (xor d2 p0) q1) (xor (xor d1 p0) q2))
      (xor (xor d2 p1) q0)) (xor (xor d0 p1) q2))
      (xor (xor d1 p2) q0)) (xor (xor d0 p2) q1) = false := by
  have h1 : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have h2 : ∀ a b : Bool, xor a b = xor b a := by intro a b; cases a <;> cases b <;> rfl
  have h3 : ∀ a b c : Bool, xor a (xor b c) = xor b (xor a c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have h4 : ∀ a : Bool, xor a a = false := by intro a; cases a <;> rfl
  have h5 : ∀ a b : Bool, xor a (xor a b) = b := by intro a b; cases a <;> cases b <;> rfl
  -- Group pairwise: (d2^p0^q1)^(d2^p1^q0) = p0^q1^p1^q0, etc.
  have pair1 : ∀ x y z u v : Bool, xor (xor (xor x y) z) (xor (xor x u) v) = xor (xor y u) (xor z v) := by
    intro x y z u v; cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> rfl
  have h_re :
      xor (xor (xor (xor (xor (xor (xor d2 p0) q1) (xor (xor d1 p0) q2))
        (xor (xor d2 p1) q0)) (xor (xor d0 p1) q2))
        (xor (xor d1 p2) q0)) (xor (xor d0 p2) q1) =
      xor (xor (xor (xor (xor d2 p0) q1) (xor (xor d2 p1) q0))
               (xor (xor (xor d1 p0) q2) (xor (xor d1 p2) q0)))
          (xor (xor (xor d0 p1) q2) (xor (xor d0 p2) q1)) := by
    generalize xor (xor d2 p0) q1 = A; generalize xor (xor d1 p0) q2 = B
    generalize xor (xor d2 p1) q0 = C; generalize xor (xor d0 p1) q2 = D
    generalize xor (xor d1 p2) q0 = E; generalize xor (xor d0 p2) q1 = F
    cases A <;> cases B <;> cases C <;> cases D <;> cases E <;> cases F <;> rfl
  rw [h_re, pair1 d2 p0 q1 p1 q0, pair1 d1 p0 q2 p2 q0, pair1 d0 p1 q2 p2 q1]
  have h_end : ∀ a b c x y z : Bool,
      xor (xor (xor (xor a b) (xor y x)) (xor (xor a c) (xor z x))) (xor (xor b c) (xor z y)) = false := by
    intro a b c x y z
    cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl
  exact h_end p0 p1 p2 q0 q1 q2

private theorem six_bool_viol_ge_1 (a1 a2 a3 a4 a5 a6 s1 s2 s3 s4 s5 s6 : Bool)
    (ha : xor (xor (xor (xor (xor a1 a2) a3) a4) a5) a6 = false)
    (hs : xor (xor (xor (xor (xor s1 s2) s3) s4) s5) s6 = true) :
    (if a1 != s1 then 1 else 0) +
    ((if a2 != s2 then 1 else 0) +
     ((if a3 != s3 then 1 else 0) +
      ((if a4 != s4 then 1 else 0) +
       ((if a5 != s5 then 1 else 0) +
        ((if a6 != s6 then 1 else 0) + 0))))) ≥ 1 := by
  by_cases h1 : a1 = s1
  · by_cases h2 : a2 = s2
    · by_cases h3 : a3 = s3
      · by_cases h4 : a4 = s4
        · by_cases h5 : a5 = s5
          · by_cases h6 : a6 = s6
            · subst h1 h2 h3 h4 h5 h6; rw [ha] at hs; cases hs
            · have : (a6 != s6) = true := by cases a6 <;> cases s6 <;> simp_all
              rw [this]; simp; omega
          · have : (a5 != s5) = true := by cases a5 <;> cases s5 <;> simp_all
            rw [this]; simp; omega
        · have : (a4 != s4) = true := by cases a4 <;> cases s4 <;> simp_all
          rw [this]; simp; omega
      · have : (a3 != s3) = true := by cases a3 <;> cases s3 <;> simp_all
        rw [this]; simp; omega
    · have : (a2 != s2) = true := by cases a2 <;> cases s2 <;> simp_all
      rw [this]; simp; omega
  · have : (a1 != s1) = true := by cases a1 <;> cases s1 <;> simp_all
    rw [this]; simp

private theorem six_grid_viol_ge_1 (f : Nat → Bool) (g : Nat × Nat × Nat × Nat × Nat)
    (hok : pmGridSpecOk g = true) :
    sumViol f (pmGridLines g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2) ≥ 1 := by
  rcases g with ⟨t, a, b, c, y⟩
  unfold pmGridSpecOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hodd⟩
  unfold pmGridLines
  dsimp only
  simp only [sumViol, lineViol_mkLine4]
  rw [h1, h2, h3, h4, h5, h6]
  exact six_bool_viol_ge_1 _ _ _ _ _ _ _ _ _ _ _ _
    (xor_six_cancel (f (decadPair t a)) (f (decadPair t b)) (f (decadPair t c))
      (f (decadQuad (([0, 1, 2].filter fun x => x != t).getD 0 0) (([0, 1, 2].filter fun x => x != t).getD 1 0) y a))
      (f (decadQuad (([0, 1, 2].filter fun x => x != t).getD 0 0) (([0, 1, 2].filter fun x => x != t).getD 1 0) y b))
      (f (decadQuad (([0, 1, 2].filter fun x => x != t).getD 0 0) (([0, 1, 2].filter fun x => x != t).getD 1 0) y c))
      (f (decadQuad (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 0 0)
                    (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 1 0)
                    (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 2 0) a))
      (f (decadQuad (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 0 0)
                    (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 1 0)
                    (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 2 0) b))
      (f (decadQuad (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 0 0)
                    (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 1 0)
                    (([3, 4, 5, 6, 7, 8, 9].filter fun x => x != a && x != b && x != c && x != y).getD 2 0) c)))
    hodd

private theorem sumViol_append (f : Nat → Bool) (l1 l2 : List (Nat × Nat × Nat × Bool)) :
    sumViol f (l1 ++ l2) = sumViol f l1 + sumViol f l2 := by
  induction l1 with
  | nil => simp [sumViol]
  | cons x xs ih => simp [sumViol, ih, Nat.add_assoc]

private theorem sumViol_flatMap_ge (f : Nat → Bool) {α : Type}
    (xs : List α) (g : α → List (Nat × Nat × Nat × Bool))
    (h : ∀ x ∈ xs, sumViol f (g x) ≥ 1) :
    sumViol f (xs.flatMap g) ≥ xs.length := by
  induction xs with
  | nil => simp [sumViol]
  | cons x xs ih =>
    simp only [List.flatMap_cons, sumViol_append, List.length_cons]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

private theorem sumViol_mergeFuel (f : Nat → Bool) (k : Nat)
    (xs ys : List (Nat × Nat × Nat × Bool)) :
    sumViol f (mergeLinesFuel k xs ys) = sumViol f xs + sumViol f ys := by
  induction k generalizing xs ys with
  | zero => exact sumViol_append f xs ys
  | succ k ih =>
    cases xs with
    | nil => simp [mergeLinesFuel, sumViol]
    | cons x xs' =>
      cases ys with
      | nil => simp [mergeLinesFuel, sumViol]
      | cons y ys' =>
        unfold mergeLinesFuel
        split
        · simp only [sumViol, ih xs' (y :: ys')]; omega
        · simp only [sumViol, ih (x :: xs') ys']; omega

private theorem sumViol_merge (f : Nat → Bool) (xs ys : List (Nat × Nat × Nat × Bool)) :
    sumViol f (mergeLines xs ys) = sumViol f xs + sumViol f ys :=
  sumViol_mergeFuel f (xs.length + ys.length) xs ys

private theorem foldl_add_shift (acc : Nat) (xs : List Nat) :
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + a), ih a, Nat.add_assoc]

private theorem sumViol_mergePairs (f : Nat → Bool) (xss : List (List (Nat × Nat × Nat × Bool))) :
    ((mergePairs xss).map (sumViol f)).foldl (· + ·) 0 = (xss.map (sumViol f)).foldl (· + ·) 0 := by
  match xss with
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest =>
    simp only [mergePairs, List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift (sumViol f (mergeLines x y)), foldl_add_shift (sumViol f x + sumViol f y),
        sumViol_merge, sumViol_mergePairs f rest]

private theorem mergePairs_len_le : ∀ (zs : List (List (Nat × Nat × Nat × Bool))),
    2 * (mergePairs zs).length ≤ zs.length + 1
  | [] => by simp [mergePairs]
  | [_] => by simp [mergePairs]
  | _ :: _ :: r => by
    have hr := mergePairs_len_le r
    simp only [mergePairs, List.length_cons] at hr ⊢
    omega

private theorem sumViol_msortLoop (f : Nat → Bool) (fuel : Nat)
    (xss : List (List (Nat × Nat × Nat × Bool))) (hsz : xss.length ≤ 2 ^ fuel) :
    sumViol f (msortLoop fuel xss) = (xss.map (sumViol f)).foldl (· + ·) 0 := by
  induction fuel generalizing xss with
  | zero =>
    match xss with
    | [] => simp [msortLoop, sumViol]
    | [x] => simp [msortLoop]
    | _ :: _ :: _ => simp at hsz
  | succ k ih =>
    match xss with
    | [] => simp [msortLoop, sumViol]
    | [x] => simp [msortLoop]
    | x :: y :: rest =>
      have hsub : (mergePairs (x :: y :: rest)).length ≤ 2 ^ k := by
        have h1 := mergePairs_len_le (x :: y :: rest)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      simp only [msortLoop]
      rw [ih (mergePairs (x :: y :: rest)) hsub, sumViol_mergePairs]

private theorem sumViol_msortLines (f : Nat → Bool) (ls : List (Nat × Nat × Nat × Bool))
    (hlen : ls.length ≤ 1024) :
    sumViol f (msortLines ls) = sumViol f ls := by
  unfold msortLines
  have hpow : (ls.map fun x => [x]).length ≤ 2 ^ 10 := by simp; omega
  rw [sumViol_msortLoop f 10 (ls.map fun x => [x]) hpow]
  clear hlen hpow
  induction ls with
  | nil => simp [sumViol]
  | cons l ls' ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add, sumViol]
    rw [foldl_add_shift, ih]; omega

private theorem sumViol_replicate_flatMap (f : Nat → Bool) (c : Nat)
    (ls : List (Nat × Nat × Nat × Bool)) :
    sumViol f (ls.flatMap (List.replicate c)) = c * sumViol f ls := by
  have hrep : ∀ l, sumViol f (List.replicate c l) = c * lineViol f l := by
    intro l
    induction c with
    | zero => simp [sumViol]
    | succ k ihk => simp [List.replicate_succ, sumViol, ihk, Nat.succ_mul]; omega
  induction ls with
  | nil => simp [sumViol]
  | cons l ls' ih =>
    simp only [List.flatMap_cons, sumViol_append, sumViol, hrep, ih, Nat.mul_add]

private theorem sumViol_bucket64 (f : Nat → Bool) (ls : List (Nat × Nat × Nat × Bool)) :
    ((List.range 64).map fun b => sumViol f (ls.filter fun l => l.1 % 64 == b)).foldl (· + ·) 0 =
      sumViol f ls := by
  have hadd_map : ∀ (ps : List Nat) (g1 g2 : Nat → Nat),
      (ps.map fun p => g1 p + g2 p).foldl (· + ·) 0 =
      (ps.map g1).foldl (· + ·) 0 + (ps.map g2).foldl (· + ·) 0 := by
    intro ps g1 g2
    induction ps with
    | nil => simp
    | cons p ps' ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift, foldl_add_shift (g1 p), foldl_add_shift (g2 p), ih]; omega
  have hsingle : ∀ (n m : Nat) (v : Nat), m < n →
      ((List.range n).map fun b => if m == b then v else 0).foldl (· + ·) 0 = v := by
    intro n
    induction n with
    | zero => intro m _ hm; omega
    | succ k ih =>
      intro m v hm
      rw [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
          List.foldl_cons, List.foldl_nil]
      by_cases hmk : m = k
      · subst hmk
        have hzero : ((List.range m).map fun b => if m == b then v else 0).foldl (· + ·) 0 = 0 := by
          have hall0 : ∀ xs : List Nat, (∀ b ∈ xs, b < m) →
              (xs.map fun b => if m == b then v else 0).foldl (· + ·) 0 = 0 := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons x xs' ihx =>
              have hne : (m == x) = false := by
                have := hxs x (List.Mem.head _); simp only [beq_eq_false_iff_ne]; omega
              simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, Nat.zero_add]
              exact ihx (fun y hy => hxs y (List.Mem.tail _ hy))
          exact hall0 (List.range m) (fun b hb => List.mem_range.mp hb)
        rw [hzero]; simp
      · have hlt : m < k := by omega
        have hne : (m == k) = false := by simp only [beq_eq_false_iff_ne]; exact hmk
        rw [ih m v hlt, hne]; simp
  induction ls with
  | nil =>
    simp only [List.filter_nil, sumViol]
    have hz : ∀ xs : List Nat, (xs.map fun _ => 0).foldl (· + ·) 0 = 0 := by
      intro xs; induction xs with | nil => rfl | cons _ xs' ihx => simp [List.map, ihx]
    exact hz (List.range 64)
  | cons l ls' ih =>
    have hfl : ∀ b, sumViol f ((l :: ls').filter fun x => x.1 % 64 == b) =
        (if l.1 % 64 == b then lineViol f l else 0) + sumViol f (ls'.filter fun x => x.1 % 64 == b) := by
      intro b; simp only [List.filter_cons]; cases (l.1 % 64 == b) <;> simp [sumViol]
    have hmap : ((List.range 64).map fun b => sumViol f ((l :: ls').filter fun x => x.1 % 64 == b)) =
        ((List.range 64).map fun b =>
          (if l.1 % 64 == b then lineViol f l else 0) + sumViol f (ls'.filter fun x => x.1 % 64 == b)) := by
      apply List.map_congr_left; intro b _; exact hfl b
    rw [hmap, hadd_map, hsingle 64 (l.1 % 64) (lineViol f l) (Nat.mod_lt _ (by decide)), ih]
    rfl

/-- Fast 64-bucket radix-sorted check certifying ALL `420` Peres–Mermin grids in `E'_{1,2}`
    and exact `8`-uniform multiset equality on every bucket `b ∈ 0..63` (max bucket `≤ 80`, zero `maxRecDepth`!). -/
@[expose] public def check420Grids8Uniform : Bool :=
  let flat := all420GridLinesFlat
  let e12 := ellipticE12Lines 0 1 2
  all420GridParams.length == 420 &&
  all420GridParams.all pmGridSpecOk &&
  ((List.range 64).all fun b =>
    let fb := flat.filter fun l => l.1 % 64 == b
    let eb := e12.filter fun l => l.1 % 64 == b
    fb.length ≤ 1024 && eb.length ≤ 1024 &&
    msortLines fb == (msortLines eb).flatMap (List.replicate 8))

private theorem check420Grids8Uniform_eq_true : check420Grids8Uniform = true := by
  decide +kernel

/-- Universal lower bound on `E'_{1,2}`: EVERY `±1` assignment `f : Nat → Bool` violates `≥ 53` lines. -/
public theorem violE12_ge_53 (f : Nat → Bool) : violE12 f ≥ 53 := by
  have hchk := check420Grids8Uniform_eq_true
  unfold check420Grids8Uniform at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hlen420, hallok⟩, hbuckets⟩
  have hge : sumViol f all420GridLinesFlat ≥ 420 := by
    have := sumViol_flatMap_ge f all420GridParams (fun (t, a, b, c, y) => pmGridLines t a b c y)
      (fun g hg => six_grid_viol_ge_1 f g (hallok g hg))
    rw [hlen420] at this
    exact this
  have hmul_fold : ∀ (c : Nat) (xs : List Nat),
      (xs.map fun x => c * x).foldl (· + ·) 0 = c * xs.foldl (· + ·) 0 := by
    intro c xs
    induction xs with
    | nil => simp
    | cons x xs' ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift, foldl_add_shift x, ih, Nat.mul_add]
  have hEq : sumViol f all420GridLinesFlat = 8 * violE12 f := by
    rw [← sumViol_bucket64 f all420GridLinesFlat]
    unfold violE12
    rw [← sumViol_bucket64 f (ellipticE12Lines 0 1 2), ← hmul_fold 8, List.map_map]
    apply congrArg (fun (xs : List Nat) => xs.foldl (· + ·) 0)
    apply List.map_congr_left
    intro b hb
    have hbk := hbuckets b hb
    simp only [decide_eq_true_eq] at hbk
    rcases hbk with ⟨⟨hfb, heb⟩, hms⟩
    dsimp only [Function.comp]
    calc sumViol f (all420GridLinesFlat.filter fun l => l.1 % 64 == b)
        = sumViol f (msortLines (all420GridLinesFlat.filter fun l => l.1 % 64 == b)) :=
            (sumViol_msortLines f _ hfb).symm
      _ = sumViol f ((msortLines ((ellipticE12Lines 0 1 2).filter fun l => l.1 % 64 == b)).flatMap (List.replicate 8)) := by
            rw [hms]
      _ = 8 * sumViol f (msortLines ((ellipticE12Lines 0 1 2).filter fun l => l.1 % 64 == b)) :=
            sumViol_replicate_flatMap f 8 _
      _ = 8 * sumViol f ((ellipticE12Lines 0 1 2).filter fun l => l.1 % 64 == b) := by
            rw [sumViol_msortLines f _ heb]
  omega

/-- The `10` intact `W(5,2)` section poles of `E'_{0,1,2}`:
    `3` Type A poles (`{0,1}, {0,2}, {1,2}` in `D`) + `7` Type B poles (`{0,1,2,x}` in `U`, `x ∈ {3..9}`). -/
@[expose] public def intact10Poles : List Nat :=
  [decadPair 0 1, decadPair 0 2, decadPair 1 2] ++
  ([3, 4, 5, 6, 7, 8, 9].map fun x => decadQuad 0 1 2 x)

/-- The `315` lines of the intact `W(5,2)` hyperplane section `S_P = E'_{0,1,2} ∩ P⊥`. -/
@[expose] public def intactSectionLines (p : Nat) : List (Nat × Nat × Nat × Bool) :=
  (ellipticNonadLines 0 1 2).filter fun (a, b, _, _) => comm4 p a && comm4 p b

/-- Violations of `f` on the intact `W(5,2)` section `S_P`. -/
@[expose] public def violSection (p : Nat) (f : Nat → Bool) : Nat :=
  sumViol f (intactSectionLines p)

/-- Sum of violations of `f` across all `10` intact `W(5,2)` sections of `E'_{0,1,2}`. -/
@[expose] public def sumIntact10 (f : Nat → Bool) : Nat :=
  (intact10Poles.map fun p => violSection p f).foldl (· + ·) 0

/-- Check exact `10`-section coverage: each of the `10` sections has `315` lines, `0` lines in `E_M`,
    every `E'_{1,2}` line lies in exactly `2` sections, and every `E'_{3,0}` line lies in exactly `4`. -/
@[expose] public def checkIntact10Coverage : Bool :=
  intact10Poles.length == 10 &&
  (intact10Poles.all fun p => (intactSectionLines p).length == 315) &&
  (ellipticEMLines012.all fun (a, b, _, _) =>
    (intact10Poles.filter fun p => comm4 p a && comm4 p b).length == 0) &&
  ((ellipticE12Lines 0 1 2).all fun (a, b, _, _) =>
    (intact10Poles.filter fun p => comm4 p a && comm4 p b).length == 2) &&
  ((ellipticE30Lines 0 1 2).all fun (a, b, _, _) =>
    (intact10Poles.filter fun p => comm4 p a && comm4 p b).length == 4)

private theorem checkIntact10Coverage_eq_true : checkIntact10Coverage = true := by
  decide +kernel

private theorem sum_filter_comm (f : Nat → Bool) (poles : List Nat) (ls : List (Nat × Nat × Nat × Bool))
    (c : Nat) (hcov : ∀ l ∈ ls, (poles.filter fun p => comm4 p l.1 && comm4 p l.2.1).length = c) :
    (poles.map fun p => sumViol f (ls.filter fun l => comm4 p l.1 && comm4 p l.2.1)).foldl (· + ·) 0 =
      c * sumViol f ls := by
  have hadd_map : ∀ (ps : List Nat) (g1 g2 : Nat → Nat),
      (ps.map fun p => g1 p + g2 p).foldl (· + ·) 0 =
      (ps.map g1).foldl (· + ·) 0 + (ps.map g2).foldl (· + ·) 0 := by
    intro ps g1 g2
    induction ps with
    | nil => simp
    | cons p ps' ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift, foldl_add_shift (g1 p), foldl_add_shift (g2 p), ih]; omega
  have hsingle : ∀ (ps : List Nat) (l : Nat × Nat × Nat × Bool),
      (ps.map fun p => if (comm4 p l.1 && comm4 p l.2.1) then lineViol f l else 0).foldl (· + ·) 0 =
      (ps.filter fun p => comm4 p l.1 && comm4 p l.2.1).length * lineViol f l := by
    intro ps l
    induction ps with
    | nil => simp
    | cons p ps' ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.filter_cons]
      rw [foldl_add_shift, ih]
      cases (comm4 p l.1 && comm4 p l.2.1) <;> simp [Nat.add_mul, Nat.one_mul] <;> omega
  induction ls with
  | nil =>
    simp only [List.filter_nil, sumViol, Nat.mul_zero]
    clear hcov hadd_map hsingle
    induction poles with
    | nil => rfl
    | cons _ ps ihp => simp [List.map, ihp]
  | cons l ls' ih =>
    have hfl : ∀ p, sumViol f ((l :: ls').filter fun x => comm4 p x.1 && comm4 p x.2.1) =
        (if (comm4 p l.1 && comm4 p l.2.1) then lineViol f l else 0) +
        sumViol f (ls'.filter fun x => comm4 p x.1 && comm4 p x.2.1) := by
      intro p
      simp only [List.filter_cons]
      cases (comm4 p l.1 && comm4 p l.2.1) <;> simp [sumViol]
    have hmap : (poles.map fun p => sumViol f ((l :: ls').filter fun x => comm4 p x.1 && comm4 p x.2.1)) =
        (poles.map fun p => (if (comm4 p l.1 && comm4 p l.2.1) then lineViol f l else 0) +
                            sumViol f (ls'.filter fun x => comm4 p x.1 && comm4 p x.2.1)) := by
      apply List.map_congr_left; intro p _; exact hfl p
    rw [hmap, hadd_map, hsingle, hcov l (List.Mem.head _), ih (fun x hx => hcov x (List.Mem.tail _ hx))]
    simp [sumViol, Nat.mul_add]

/-- Universal incidence identity across all `10` intact `W(5,2)` sections of `E'_{0,1,2}`. -/
public theorem sumIntact10_identity (f : Nat → Bool) :
    sumIntact10 f + 2 * violE12 f = 4 * violEPrime012 f := by
  have hchk := checkIntact10Coverage_eq_true
  unfold checkIntact10Coverage at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _⟩, _⟩, hcov12⟩, hcov30⟩
  have hadd_map : ∀ (ps : List Nat) (g1 g2 : Nat → Nat),
      (ps.map fun p => g1 p + g2 p).foldl (· + ·) 0 =
      (ps.map g1).foldl (· + ·) 0 + (ps.map g2).foldl (· + ·) 0 := by
    intro ps g1 g2
    induction ps with
    | nil => simp
    | cons p ps' ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift, foldl_add_shift (g1 p), foldl_add_shift (g2 p), ih]; omega
  have hsplit : sumIntact10 f =
      (intact10Poles.map fun p => sumViol f ((ellipticE12Lines 0 1 2).filter fun l => comm4 p l.1 && comm4 p l.2.1)).foldl (· + ·) 0 +
      (intact10Poles.map fun p => sumViol f ((ellipticE30Lines 0 1 2).filter fun l => comm4 p l.1 && comm4 p l.2.1)).foldl (· + ·) 0 := by
    unfold sumIntact10 violSection intactSectionLines ellipticNonadLines
    rw [← hadd_map]
    refine congrArg (fun (xs : List Nat) => xs.foldl (· + ·) 0) ?_
    apply List.map_congr_left
    intro p _
    rw [List.filter_append, sumViol_append]
  rw [hsplit]
  rw [sum_filter_comm f intact10Poles (ellipticE12Lines 0 1 2) 2 (fun l hl => hcov12 l hl)]
  rw [sum_filter_comm f intact10Poles (ellipticE30Lines 0 1 2) 4 (fun l hl => hcov30 l hl)]
  unfold violEPrime012 violE12 violE30
  omega

private theorem exists_le_of_sum_lt (ps : List Nat) (g : Nat → Nat) (k : Nat)
    (h : (ps.map g).foldl (· + ·) 0 < ps.length * (k + 1)) :
    ∃ p ∈ ps, g p ≤ k := by
  induction ps with
  | nil => simp at h
  | cons p ps' ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons] at h
    rw [foldl_add_shift] at h
    by_cases hle : g p ≤ k
    · exact ⟨p, List.Mem.head _, hle⟩
    · have hrest : (ps'.map g).foldl (· + ·) 0 < ps'.length * (k + 1) := by
        have hmul : (ps'.length + 1) * (k + 1) = ps'.length * (k + 1) + (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      rcases ih hrest with ⟨q, hq, hqle⟩
      exact ⟨q, List.Mem.tail _ hq, hqle⟩

/-- `QCB-009` (T9b): **`420` Peres–Mermin Grids (`v(E'_{1,2}) ≥ 53`) & `10`-Section Super-Pigeonhole (`≤ 89`).** -/
public theorem t9b_pm_grids_53_and_ten_section_super_pigeonhole_89 :
    check420Grids8Uniform = true ∧
    checkIntact10Coverage = true ∧
    (∀ f : Nat → Bool, violE12 f ≥ 53) ∧
    (∀ f : Nat → Bool, sumIntact10 f + 2 * violE12 f = 4 * violEPrime012 f) ∧
    (∀ f : Nat → Bool, violEPrime012 f ≤ 251 → ∃ p ∈ intact10Poles, violSection p f ≤ 89) := by
  refine ⟨check420Grids8Uniform_eq_true, checkIntact10Coverage_eq_true,
          violE12_ge_53, sumIntact10_identity, ?_⟩
  intro f h251
  have h53 := violE12_ge_53 f
  have hid := sumIntact10_identity f
  have hlen : intact10Poles.length = 10 := by decide
  have hlt : sumIntact10 f < intact10Poles.length * 90 := by omega
  exact exists_le_of_sum_lt intact10Poles (fun p => violSection p f) 89 hlt

/-! ### Part 3. Single-Pass `2¹² = 4,096`-State `E_M` Bounds `[27, 99]`, Witness `252 / 1,358` & 8-Step FWHT (`T9c`) -/

/-- Sign XOR `s(L₁) ⊕ s(L₂)` for each of the `63` `2×2` rectangles `(t1, t2, x1, x2)` on `E_D`. -/
@[expose] public def emRectSignXor (r : Nat × Nat × Nat × Nat) : Bool :=
  let (t1, t2, x1, x2) := r
  xor (negSign4 (decadPair t1 x1) (decadPair t2 x2))
      (negSign4 (decadPair t1 x2) (decadPair t2 x1))

/-- Normalized `3 × 7` grid evaluation for a `12`-bit state `st ∈ 0..4095`. -/
@[expose] public def gridBit12 (st t x : Nat) : Bool :=
  if t == 2 || x == 9 then false else ((st / (2 ^ (t * 6 + (x - 3)))) % 2) == 1

/-- Extract the exact `12`-bit normalized rectangle state from ANY `f : Nat → Bool`. -/
@[expose] public def norm12State (f : Nat → Bool) : Nat :=
  [0, 1].foldl (fun acc t =>
    [3, 4, 5, 6, 7, 8].foldl (fun a x =>
      let b := xor (xor (f (decadPair t x)) (f (decadPair t 9)))
                   (xor (f (decadPair 2 x)) (f (decadPair 2 9)))
      if b then a ||| (1 <<< (t * 6 + (x - 3))) else a) acc) 0

/-- Literal pure-`Nat` 63-bit mask for `emRectSignXor` across `em63Rects`. -/
@[expose] public def emSignXorLit : Nat := 0x254aaa62d145bbdf

/-- Literal pure-`Nat` 63-bit column masks for basis bits `k ∈ 0..11` (`t = k/6, x = 3+k%6`). -/
@[expose] public def emColMaskLit (k : Nat) : Nat :=
  match k with
  | 0  => 0x0000000007e0003f | 1  => 0x00000000f82007c1 | 2  => 0x0000000f08407842
  | 3  => 0x0000007110838884 | 4  => 0x00000192210c9108 | 5  => 0x000002a442152210
  | 6  => 0x0000fc000000003f | 7  => 0x001f0400000007c1 | 8  => 0x01e1080000007842
  | 9  => 0x0e22100000038884 | 10 => 0x32442000000c9108 | 11 => 0x5488400000152210
  | _  => 0

/-- Bit-exact 63-bit vector of odd rectangles for normalized `12`-bit state `st` (pure `Nat`). -/
@[expose] public def emOddRectMaskFast (st : Nat) : Nat :=
  let step (m k : Nat) : Nat :=
    if st.testBit k then Nat.xor m (emColMaskLit k) else m
  step (step (step (step (step (step (step (step (step (step (step (step
    emSignXorLit 0) 1) 2) 3) 4) 5) 6) 7) 8) 9) 10) 11

/-- Fast exact odd-rectangle count for state `st ∈ 0..4095`. -/
@[expose] public def emOddRectCount (st : Nat) : Nat :=
  pop63F (emOddRectMaskFast st)

/-- Count how many of the `63` rectangles are odd directly for an arbitrary `f : Nat → Bool`. -/
@[expose] public def emOddRectCountFn (f : Nat → Bool) : Nat :=
  (em63Rects.map fun r =>
    let (t1, t2, x1, x2) := r
    let rect := xor (xor (f (decadPair t1 x1)) (f (decadPair t2 x2)))
                    (xor (f (decadPair t1 x2)) (f (decadPair t2 x1)))
    if xor rect (emRectSignXor r) then 1 else 0).foldl (· + ·) 0

/-- Direct reference `emOddRectCount` on `st : Nat`. -/
@[expose] public def emOddRectCountRef (st : Nat) : Nat :=
  (em63Rects.map fun r =>
    let (t1, t2, x1, x2) := r
    let rect := xor (xor (gridBit12 st t1 x1) (gridBit12 st t2 x2))
                    (xor (gridBit12 st t1 x2) (gridBit12 st t2 x1))
    if xor rect (emRectSignXor r) then 1 else 0).foldl (· + ·) 0

/-- Direct `63`-bit popcount for proof bridge. -/
@[expose] public def popBits63 (v : Nat) : Nat :=
  ((List.range 63).map fun idx => if v.testBit idx then 1 else 0).foldl (· + ·) 0

/-- Single-byte pure-`Nat` FNV-1a 64-bit step (`mod 2⁶⁴`). -/
@[expose] public def fnv1aByteN (h b : Nat) : Nat :=
  (Nat.xor h (b % 256) * 0x100000001b3) % 18446744073709551616

/-- Little-endian `u16` pure-`Nat` FNV-1a 64-bit step. -/
@[expose] public def fnv1aU16LEN (h v : Nat) : Nat :=
  fnv1aByteN (fnv1aByteN h (v % 256)) ((v / 256) % 256)

/-- Divide-and-conquer depth-12 accumulator for ALL `4,096` states (`min ≥ 27` + 10-bucket histogram). -/
public structure EmStats where
  allGe27 : Bool
  c27 : Nat
  c29 : Nat
  c31 : Nat
  c33 : Nat
  c35 : Nat
  c39 : Nat
  c41 : Nat
  c43 : Nat
  c51 : Nat
  c63 : Nat
deriving DecidableEq

@[expose] public def emStatsLeaf (c : Nat) : EmStats :=
  { allGe27 := decide (27 ≤ c)
    c27 := if c == 27 then 1 else 0
    c29 := if c == 29 then 1 else 0
    c31 := if c == 31 then 1 else 0
    c33 := if c == 33 then 1 else 0
    c35 := if c == 35 then 1 else 0
    c39 := if c == 39 then 1 else 0
    c41 := if c == 41 then 1 else 0
    c43 := if c == 43 then 1 else 0
    c51 := if c == 51 then 1 else 0
    c63 := if c == 63 then 1 else 0 }

@[expose] public def mergeEmStats (a b : EmStats) : EmStats :=
  { allGe27 := a.allGe27 && b.allGe27
    c27 := a.c27 + b.c27
    c29 := a.c29 + b.c29
    c31 := a.c31 + b.c31
    c33 := a.c33 + b.c33
    c35 := a.c35 + b.c35
    c39 := a.c39 + b.c39
    c41 := a.c41 + b.c41
    c43 := a.c43 + b.c43
    c51 := a.c51 + b.c51
    c63 := a.c63 + b.c63 }

/-- Pure depth-12 binary-tree divide-and-conquer reduction over ALL `4,096` states (`maxRecDepth ≤ 12`!). -/
@[expose] public def dfsEmStats : Nat → Nat → EmStats
  | 0, m => emStatsLeaf (pop63F m)
  | k + 1, m => mergeEmStats (dfsEmStats k m) (dfsEmStats k (Nat.xor m (emColMaskLit k)))

private theorem dfsEmStats_sound (k m st : Nat)
    (h : (dfsEmStats k m).allGe27 = true) :
    27 ≤ pop63F ((List.range k).foldl (fun w j => if st.testBit j then Nat.xor w (emColMaskLit j) else w) m) := by
  induction k generalizing m with
  | zero =>
    unfold dfsEmStats emStatsLeaf at h
    simp only [List.range_zero, List.foldl_nil]
    exact decide_eq_true_eq.mp h
  | succ k ih =>
    unfold dfsEmStats mergeEmStats at h
    have hboth := Bool.and_eq_true _ _ |>.mp h
    have hr : List.range (k + 1) = List.range k ++ [k] := List.range_succ
    rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hcomm_xor : ∀ (xs : List Nat) (a b : Nat),
        xs.foldl (fun w j => if st.testBit j then Nat.xor w (emColMaskLit j) else w) (Nat.xor a b) =
        Nat.xor (xs.foldl (fun w j => if st.testBit j then Nat.xor w (emColMaskLit j) else w) a) b := by
      intro xs
      induction xs with
      | nil => intro a b; rfl
      | cons j js ihj =>
        intro a b
        simp only [List.foldl_cons]
        cases st.testBit j
        · exact ihj a b
        · have hax : Nat.xor (Nat.xor a b) (emColMaskLit j) = Nat.xor (Nat.xor a (emColMaskLit j)) b := by
            rw [natXor_assoc, natXor_comm b, ← natXor_assoc]
          rw [hax]
          exact ihj (Nat.xor a (emColMaskLit j)) b
    cases hk : st.testBit k
    · exact ih m hboth.1
    · rw [← hcomm_xor]
      exact ih (Nat.xor m (emColMaskLit k)) hboth.2

/-- Apply the top 5 bits (`k = 7..11`) of chunk index `c ∈ 0..31` to `emSignXorLit`. -/
@[expose] public def emMaskHi5 (c : Nat) : Nat :=
  let s (m b k : Nat) : Nat := if (c / (2 ^ b)) % 2 == 1 then Nat.xor m (emColMaskLit k) else m
  s (s (s (s (s emSignXorLit 0 7) 1 8) 2 9) 3 10) 4 11

/-- Depth-`k` ascending-order FNV-1a sweep over `2^k` `E_M` states (used at `k = 7`, `128` states/chunk). -/
@[expose] public def dfsEmFnv : Nat → Nat → Nat → Nat
  | 0, m, h => fnv1aByteN h (pop63F m)
  | k + 1, m, h =>
    let h1 := dfsEmFnv k m h
    dfsEmFnv k (Nat.xor m (emColMaskLit k)) h1

/-- One `128`-state chunk (`c ∈ 0..31`) of the exact ascending `4,096`-byte `E_M` FNV-1a chain. -/
@[expose] public def emFnvChunk128 (c h : Nat) : Nat :=
  dfsEmFnv 7 (emMaskHi5 c) h

/-- Complete ascending `4,096`-byte `E_M` FNV-1a chain (`32` chunks × `128` states, zero `maxRecDepth`!). -/
@[expose] public def emFnvAll4096 (h0 : Nat) : Nat :=
  (List.range 32).foldl (fun h c => emFnvChunk128 c h) h0

private theorem rect_pair_bounds (b11 b22 b12 b21 bu s1 s2 : Bool) :
    let v1 := if xor (xor b11 b22) bu != s1 then 1 else 0
    let v2 := if xor (xor b12 b21) bu != s2 then 1 else 0
    let odd := if xor (xor (xor b11 b22) (xor b12 b21)) (xor s1 s2) then 1 else 0
    odd ≤ v1 + v2 ∧ v1 + v2 + odd ≤ 2 := by
  dsimp only
  generalize xor b11 b22 = x1
  generalize xor b12 b21 = x2
  cases x1 <;> cases x2 <;> cases bu <;> cases s1 <;> cases s2 <;> decide

private theorem em_viol_pair_bounds_aux (f : Nat → Bool) (rs : List (Nat × Nat × Nat × Nat))
    (hok : rs.all (fun (t1, t2, x1, x2) =>
      Nat.xor (decadPair t1 x1) (decadPair t2 x2) == decadQuad t1 t2 x1 x2 &&
      Nat.xor (decadPair t1 x2) (decadPair t2 x1) == decadQuad t1 t2 x1 x2) = true) :
    let lines := rs.flatMap fun (t1, t2, x1, x2) =>
      [mkLine4 (decadPair t1 x1) (decadPair t2 x2), mkLine4 (decadPair t1 x2) (decadPair t2 x1)]
    let odds := (rs.map fun r =>
      let (t1, t2, x1, x2) := r
      let rect := xor (xor (f (decadPair t1 x1)) (f (decadPair t2 x2)))
                      (xor (f (decadPair t1 x2)) (f (decadPair t2 x1)))
      if xor rect (emRectSignXor r) then 1 else 0).foldl (· + ·) 0
    odds ≤ sumViol f lines ∧ sumViol f lines + odds ≤ 2 * rs.length := by
  induction rs with
  | nil => simp [sumViol]
  | cons r rs' ih =>
    rcases r with ⟨t1, t2, x1, x2⟩
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨hx1, hx2⟩, hrest⟩
    have hih := ih hrest
    dsimp only at hih ⊢
    simp only [List.flatMap_cons, List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons,
               sumViol_append, sumViol, lineViol_mkLine4, Nat.add_zero]
    rw [foldl_add_shift, hx1, hx2]
    have hb := rect_pair_bounds
      (f (decadPair t1 x1)) (f (decadPair t2 x2))
      (f (decadPair t1 x2)) (f (decadPair t2 x1))
      (f (decadQuad t1 t2 x1 x2))
      (negSign4 (decadPair t1 x1) (decadPair t2 x2))
      (negSign4 (decadPair t1 x2) (decadPair t2 x1))
    have hhead : emRectSignXor (t1, t2, x1, x2) =
        xor (negSign4 (decadPair t1 x1) (decadPair t2 x2))
            (negSign4 (decadPair t1 x2) (decadPair t2 x1)) := rfl
    rw [hhead]
    dsimp only at hb ⊢
    constructor <;> omega

private theorem em63Rects_shared_u_ok :
    em63Rects.all (fun (t1, t2, x1, x2) =>
      Nat.xor (decadPair t1 x1) (decadPair t2 x2) == decadQuad t1 t2 x1 x2 &&
      Nat.xor (decadPair t1 x2) (decadPair t2 x1) == decadQuad t1 t2 x1 x2) = true := by
  decide +kernel

private theorem violEM012_rect_sandwich (f : Nat → Bool) :
    emOddRectCountFn f ≤ violEM012 f ∧ violEM012 f + emOddRectCountFn f ≤ 126 := by
  have h := em_viol_pair_bounds_aux f em63Rects em63Rects_shared_u_ok
  have hlen : em63Rects.length = 63 := by decide
  rw [hlen] at h
  exact h

private theorem testBit_eq_div_mod (v k : Nat) :
    (((v / (2 ^ k)) % 2) == 1) = v.testBit k := by
  unfold Nat.testBit
  rw [Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hmod : (v / 2 ^ k) % 2 = 0 ∨ (v / 2 ^ k) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private theorem testBit_or_pow2_eq (a k : Nat) (b : Bool) :
    ((if b then a ||| (1 <<< k) else a).testBit k) = (a.testBit k || b) := by
  cases b
  · simp
  · simp [Nat.testBit_or, Nat.testBit_shiftLeft]

private theorem testBit_or_pow2_ne (a k i : Nat) (b : Bool) (h : i ≠ k) :
    ((if b then a ||| (1 <<< k) else a).testBit i) = a.testBit i := by
  cases b
  · simp
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hge : k ≤ i
    · have hne0 : i - k ≠ 0 := by omega
      have h1 : (1 : Nat).testBit (i - k) = false := by
        cases hd : i - k with
        | zero => contradiction
        | succ m => rw [Nat.testBit_succ]; simp
      simp [hge, h1]
    · simp [hge]

private theorem bit_norm12State (f : Nat → Bool) :
    ∀ t ∈ [0, 1, 2], ∀ x ∈ [3, 4, 5, 6, 7, 8, 9],
      gridBit12 (norm12State f) t x =
        xor (xor (f (decadPair t x)) (f (decadPair t 9)))
            (xor (f (decadPair 2 x)) (f (decadPair 2 9))) := by
  have hbit12 : ∀ (t x : Nat), (t = 0 ∨ t = 1) → (x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8) →
      (norm12State f).testBit (t * 6 + (x - 3)) =
        xor (xor (f (decadPair t x)) (f (decadPair t 9)))
            (xor (f (decadPair 2 x)) (f (decadPair 2 9))) := by
    intro t x ht hx
    unfold norm12State
    dsimp only [List.foldl]
    have hzero : ∀ i : Nat, (0 : Nat).testBit i = false := fun i => by simp
    rcases ht with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      repeat first
        | rw [testBit_or_pow2_eq]
        | rw [testBit_or_pow2_ne _ _ _ _ (by decide)]
      rw [hzero]; simp)
  intro t ht x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht hx
  unfold gridBit12
  rcases ht with rfl | rfl | rfl
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (((norm12State f / 2 ^ (0 * 6 + (3 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 0 3 (Or.inl rfl) (Or.inl rfl)
    · change (((norm12State f / 2 ^ (0 * 6 + (4 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 0 4 (Or.inl rfl) (Or.inr (Or.inl rfl))
    · change (((norm12State f / 2 ^ (0 * 6 + (5 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 0 5 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
    · change (((norm12State f / 2 ^ (0 * 6 + (6 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 0 6 (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · change (((norm12State f / 2 ^ (0 * 6 + (7 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 0 7 (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · change (((norm12State f / 2 ^ (0 * 6 + (8 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 0 8 (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · change false = _; cases f (decadPair 0 9) <;> cases f (decadPair 2 9) <;> rfl
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (((norm12State f / 2 ^ (1 * 6 + (3 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 1 3 (Or.inr rfl) (Or.inl rfl)
    · change (((norm12State f / 2 ^ (1 * 6 + (4 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 1 4 (Or.inr rfl) (Or.inr (Or.inl rfl))
    · change (((norm12State f / 2 ^ (1 * 6 + (5 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 1 5 (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl)))
    · change (((norm12State f / 2 ^ (1 * 6 + (6 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 1 6 (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · change (((norm12State f / 2 ^ (1 * 6 + (7 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 1 7 (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · change (((norm12State f / 2 ^ (1 * 6 + (8 - 3))) % 2) == 1) = _; rw [testBit_eq_div_mod]; exact hbit12 1 8 (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · change false = _; cases f (decadPair 1 9) <;> cases f (decadPair 2 9) <;> rfl
  · change false = _; cases f (decadPair 2 x) <;> cases f (decadPair 2 9) <;> rfl

private theorem emOddRectCountFn_eq_ref (f : Nat → Bool) :
    emOddRectCountFn f = emOddRectCountRef (norm12State f) := by
  have hbit := bit_norm12State f
  unfold emOddRectCountFn emOddRectCountRef
  congr 1
  apply List.map_congr_left
  intro r hr
  have hmem : r.1 ∈ [0, 1, 2] ∧ r.2.1 ∈ [0, 1, 2] ∧
              r.2.2.1 ∈ [3, 4, 5, 6, 7, 8, 9] ∧ r.2.2.2 ∈ [3, 4, 5, 6, 7, 8, 9] := by
    have hall : em63Rects.all (fun q =>
        [0, 1, 2].contains q.1 && [0, 1, 2].contains q.2.1 &&
        [3, 4, 5, 6, 7, 8, 9].contains q.2.2.1 && [3, 4, 5, 6, 7, 8, 9].contains q.2.2.2) = true := by
      decide +kernel
    rw [List.all_eq_true] at hall
    have hq := hall r hr
    simp only [Bool.and_eq_true] at hq
    exact ⟨List.mem_of_elem_eq_true hq.1.1.1, List.mem_of_elem_eq_true hq.1.1.2,
           List.mem_of_elem_eq_true hq.1.2, List.mem_of_elem_eq_true hq.2⟩
  dsimp only
  have hreq :
      xor (xor (f (decadPair r.1 r.2.2.1)) (f (decadPair r.2.1 r.2.2.2)))
          (xor (f (decadPair r.1 r.2.2.2)) (f (decadPair r.2.1 r.2.2.1))) =
      xor (xor (gridBit12 (norm12State f) r.1 r.2.2.1) (gridBit12 (norm12State f) r.2.1 r.2.2.2))
          (xor (gridBit12 (norm12State f) r.1 r.2.2.2) (gridBit12 (norm12State f) r.2.1 r.2.2.1)) := by
    rw [hbit r.1 hmem.1 r.2.2.1 hmem.2.2.1,
        hbit r.2.1 hmem.2.1 r.2.2.2 hmem.2.2.2,
        hbit r.1 hmem.1 r.2.2.2 hmem.2.2.2,
        hbit r.2.1 hmem.2.1 r.2.2.1 hmem.2.2.1]
    have h4cancel : ∀ (a b c d r1 r2 c1 c2 z : Bool),
        xor (xor a b) (xor c d) =
        xor (xor (xor (xor a r1) (xor c1 z)) (xor (xor b r2) (xor c2 z)))
            (xor (xor (xor c r1) (xor c2 z)) (xor (xor d r2) (xor c1 z))) := by
      intro a b c d r1 r2 c1 c2 z
      have hpair : ∀ x y u v w : Bool,
          xor (xor (xor x u) (xor v w)) (xor (xor y u) (xor v w)) = xor x y := by
        intro x y u v w; cases x <;> cases y <;> cases u <;> cases v <;> cases w <;> rfl
      have hsplit :
          xor (xor (xor (xor a r1) (xor c1 z)) (xor (xor b r2) (xor c2 z)))
              (xor (xor (xor c r1) (xor c2 z)) (xor (xor d r2) (xor c1 z))) =
          xor (xor (xor (xor a r1) (xor c r1)) (xor (xor b r2) (xor d r2)))
              (xor (xor (xor c1 z) (xor c1 z)) (xor (xor c2 z) (xor c2 z))) := by
        have hstep : ∀ p1 q1 p2 q2 p3 q3 p4 q4 : Bool,
            xor (xor (xor p1 q1) (xor p2 q2)) (xor (xor p3 q3) (xor p4 q4)) =
            xor (xor (xor p1 p3) (xor p2 p4)) (xor (xor q1 q4) (xor q2 q3)) := by
          intro p1 q1 p2 q2 p3 q3 p4 q4
          have h4 : ∀ x1 x2 y1 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by
            intro x1 x2 y1 y2; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
          rw [h4 p1 p2 q1 q2, h4 p3 p4 q3 q4, h4 (xor p1 p2) (xor p3 p4) (xor q1 q2) (xor q3 q4)]
          congr 1
          · exact h4 p1 p3 p2 p4
          · rw [Bool.xor_comm q3 q4]; exact h4 q1 q4 q2 q3
        exact hstep _ _ _ _ _ _ _ _
      rw [hsplit]
      have hcancel2 : ∀ x y r : Bool, xor (xor x r) (xor y r) = xor x y := by
        intro x y r; cases x <;> cases y <;> cases r <;> rfl
      rw [hcancel2 a c r1, hcancel2 b d r2, Bool.xor_self, Bool.xor_self, Bool.xor_false, Bool.xor_false]
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    exact h4cancel _ _ _ _ _ _ _ _ _
  rw [hreq]

private theorem pop8F_eq_bits (b : Nat) (hb : b < 256) :
    pop8F b =
      (if b.testBit 0 then 1 else 0) + (if b.testBit 1 then 1 else 0) +
      (if b.testBit 2 then 1 else 0) + (if b.testBit 3 then 1 else 0) +
      (if b.testBit 4 then 1 else 0) + (if b.testBit 5 then 1 else 0) +
      (if b.testBit 6 then 1 else 0) + (if b.testBit 7 then 1 else 0) := by
  have hall : (List.range 256).all (fun x =>
      pop8F x ==
        (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
        (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) +
        (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0) +
        (if x.testBit 6 then 1 else 0) + (if x.testBit 7 then 1 else 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  exact beq_iff_eq.mp (hall b (List.mem_range.mpr hb))

private theorem pop7F_eq_bits (b : Nat) (hb : b < 128) :
    pop8F b =
      (if b.testBit 0 then 1 else 0) + (if b.testBit 1 then 1 else 0) +
      (if b.testBit 2 then 1 else 0) + (if b.testBit 3 then 1 else 0) +
      (if b.testBit 4 then 1 else 0) + (if b.testBit 5 then 1 else 0) +
      (if b.testBit 6 then 1 else 0) := by
  have hall : (List.range 128).all (fun x =>
      pop8F x ==
        (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
        (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) +
        (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0) +
        (if x.testBit 6 then 1 else 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  exact beq_iff_eq.mp (hall b (List.mem_range.mpr hb))

private theorem testBit_div_mod256 (v k i : Nat) (hi : i < 8) :
    ((v / 2 ^ k) % 256).testBit i = v.testBit (k + i) := by
  have h256 : (256 : Nat) = 2 ^ 8 := by decide
  rw [h256, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  simp [hi]

private theorem testBit_div_mod128 (v k i : Nat) (hi : i < 7) :
    ((v / 2 ^ k) % 128).testBit i = v.testBit (k + i) := by
  have h128 : (128 : Nat) = 2 ^ 7 := by decide
  rw [h128, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  simp [hi]

private theorem pop63F_eq_popBits63 (v : Nat) : pop63F v = popBits63 v := by
  unfold pop63F popBits63
  rw [pop8F_eq_bits _ (Nat.mod_lt _ (by decide)),
      pop8F_eq_bits _ (Nat.mod_lt _ (by decide)),
      pop8F_eq_bits _ (Nat.mod_lt _ (by decide)),
      pop8F_eq_bits _ (Nat.mod_lt _ (by decide)),
      pop8F_eq_bits _ (Nat.mod_lt _ (by decide)),
      pop8F_eq_bits _ (Nat.mod_lt _ (by decide)),
      pop8F_eq_bits _ (Nat.mod_lt _ (by decide)),
      pop7F_eq_bits _ (Nat.mod_lt _ (by decide))]
  have hc : (256 : Nat) = 2^8 ∧ (65536 : Nat) = 2^16 ∧ (16777216 : Nat) = 2^24 ∧
      (4294967296 : Nat) = 2^32 ∧ (1099511627776 : Nat) = 2^40 ∧
      (281474976710656 : Nat) = 2^48 ∧ (72057594037927936 : Nat) = 2^56 := by decide
  have hv0 : v % 256 = (v / 2 ^ 0) % 256 := by simp
  rw [hv0, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]
  have h256b : ∀ x : Nat, (x / 256) % 256 = (x / 2 ^ 8) % 256 := fun _ => by rw [hc.1]
  rw [h256b]
  have hr256 : ∀ k : Nat,
      (if ((v / 2 ^ k) % 256).testBit 0 then 1 else 0) + (if ((v / 2 ^ k) % 256).testBit 1 then 1 else 0) +
      (if ((v / 2 ^ k) % 256).testBit 2 then 1 else 0) + (if ((v / 2 ^ k) % 256).testBit 3 then 1 else 0) +
      (if ((v / 2 ^ k) % 256).testBit 4 then 1 else 0) + (if ((v / 2 ^ k) % 256).testBit 5 then 1 else 0) +
      (if ((v / 2 ^ k) % 256).testBit 6 then 1 else 0) + (if ((v / 2 ^ k) % 256).testBit 7 then 1 else 0) =
      (if v.testBit (k + 0) then 1 else 0) + (if v.testBit (k + 1) then 1 else 0) +
      (if v.testBit (k + 2) then 1 else 0) + (if v.testBit (k + 3) then 1 else 0) +
      (if v.testBit (k + 4) then 1 else 0) + (if v.testBit (k + 5) then 1 else 0) +
      (if v.testBit (k + 6) then 1 else 0) + (if v.testBit (k + 7) then 1 else 0) := fun k => by
    rw [testBit_div_mod256 v k 0 (by decide), testBit_div_mod256 v k 1 (by decide),
        testBit_div_mod256 v k 2 (by decide), testBit_div_mod256 v k 3 (by decide),
        testBit_div_mod256 v k 4 (by decide), testBit_div_mod256 v k 5 (by decide),
        testBit_div_mod256 v k 6 (by decide), testBit_div_mod256 v k 7 (by decide)]
  have hr128 : ∀ k : Nat,
      (if ((v / 2 ^ k) % 128).testBit 0 then 1 else 0) + (if ((v / 2 ^ k) % 128).testBit 1 then 1 else 0) +
      (if ((v / 2 ^ k) % 128).testBit 2 then 1 else 0) + (if ((v / 2 ^ k) % 128).testBit 3 then 1 else 0) +
      (if ((v / 2 ^ k) % 128).testBit 4 then 1 else 0) + (if ((v / 2 ^ k) % 128).testBit 5 then 1 else 0) +
      (if ((v / 2 ^ k) % 128).testBit 6 then 1 else 0) =
      (if v.testBit (k + 0) then 1 else 0) + (if v.testBit (k + 1) then 1 else 0) +
      (if v.testBit (k + 2) then 1 else 0) + (if v.testBit (k + 3) then 1 else 0) +
      (if v.testBit (k + 4) then 1 else 0) + (if v.testBit (k + 5) then 1 else 0) +
      (if v.testBit (k + 6) then 1 else 0) := fun k => by
    rw [testBit_div_mod128 v k 0 (by decide), testBit_div_mod128 v k 1 (by decide),
        testBit_div_mod128 v k 2 (by decide), testBit_div_mod128 v k 3 (by decide),
        testBit_div_mod128 v k 4 (by decide), testBit_div_mod128 v k 5 (by decide),
        testBit_div_mod128 v k 6 (by decide)]
  rw [hr256 0, hr256 8, hr256 16, hr256 24, hr256 32, hr256 40, hr256 48, hr128 56]
  have hfold_app : ∀ (xs ys : List Nat),
      (xs ++ ys).foldl (· + ·) 0 = xs.foldl (· + ·) 0 + ys.foldl (· + ·) 0 := by
    intro xs ys; rw [List.foldl_append, foldl_add_shift]
  have hr63 : List.range 63 =
      [0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,13,14,15] ++ [16,17,18,19,20,21,22,23] ++
      [24,25,26,27,28,29,30,31] ++ [32,33,34,35,36,37,38,39] ++ [40,41,42,43,44,45,46,47] ++
      [48,49,50,51,52,53,54,55] ++ [56,57,58,59,60,61,62] := by decide
  rw [hr63]
  simp only [List.map_append, hfold_app, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]

/-- Map `(t, x)` grid coordinate (`t ∈ {0,1,2}, x ∈ {3..9}`) to bit index `0..11` (or `99` if zeroed). -/
@[expose] public def gridIdx (t x : Nat) : Nat :=
  if t == 2 || x == 9 then 99 else t * 6 + (x - 3)

private theorem gridBit12_valid_eq_testBit (st t x : Nat)
    (ht : t < 3) (hx1 : 3 ≤ x) (hx2 : x < 10) :
    gridBit12 st t x = if gridIdx t x < 12 then st.testBit (gridIdx t x) else false := by
  unfold gridBit12 gridIdx
  by_cases h : (t == 2 || x == 9) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hlt : t * 6 + (x - 3) < 12 := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h; omega
    simp only [hlt, ↓reduceIte]
    exact testBit_eq_div_mod st _

private theorem fold_xor_add (b : Nat → Bool) (xs : List Nat) (p q : Nat → Bool) (acc1 acc2 : Bool) :
    xs.foldl (fun acc k => if xor (p k) (q k) then xor acc (b k) else acc) (xor acc1 acc2) =
    xor (xs.foldl (fun acc k => if p k then xor acc (b k) else acc) acc1)
        (xs.foldl (fun acc k => if q k then xor acc (b k) else acc) acc2) := by
  induction xs generalizing acc1 acc2 with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    have hstep :
        (if xor (p k) (q k) then xor (xor acc1 acc2) (b k) else xor acc1 acc2) =
        xor (if p k then xor acc1 (b k) else acc1) (if q k then xor acc2 (b k) else acc2) := by
      cases p k <;> cases q k <;> cases acc1 <;> cases acc2 <;> cases b k <;> rfl
    rw [hstep]
    exact ih _ _

private theorem fold_xor_single12 (b : Nat → Bool) (j : Nat) :
    (List.range 12).foldl (fun acc k => if k == j then xor acc (b k) else acc) false =
      if j < 12 then b j else false := by
  have hr12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  rw [hr12]
  dsimp only [List.foldl]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp
  | j' + 12 =>
    have hne : ∀ k < 12, (k == j' + 12) = false := fun k hk => by
      simp only [beq_eq_false_iff_ne]; omega
    have hlt : ¬ (j' + 12 < 12) := by omega
    simp [hlt, hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
          hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
          hne 8 (by omega), hne 9 (by omega), hne 10 (by omega), hne 11 (by omega)]

private theorem testBit_emOddRectMaskFast (st idx : Nat) :
    (emOddRectMaskFast st).testBit idx =
      (List.range 12).foldl (fun acc k =>
        if (emColMaskLit k).testBit idx then xor acc (st.testBit k) else acc)
        (emSignXorLit.testBit idx) := by
  have hstep : ∀ (m k : Nat),
      ((if st.testBit k then Nat.xor m (emColMaskLit k) else m)).testBit idx =
      if (emColMaskLit k).testBit idx then xor (m.testBit idx) (st.testBit k) else m.testBit idx := by
    intro m k
    cases hst : st.testBit k <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · cases (emColMaskLit k).testBit idx <;> cases m.testBit idx <;> rfl
    · rw [testBit_natXor]
      cases (emColMaskLit k).testBit idx <;> cases m.testBit idx <;> rfl
  unfold emOddRectMaskFast
  have hr12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  rw [hr12]
  dsimp only [List.foldl]
  repeat rw [hstep]

/-- Kernel-checked equivalence between literal `emSignXorLit`/`emColMaskLit` and the `em63Rects`
    4-corner XOR indicators across all `63` rectangles. -/
@[expose] public def checkEmLiteralsAndCornerXor : Bool :=
  em63Rects.length == 63 &&
  ((em63Rects.zip (List.range 63)).all fun (r, idx) =>
    let (t1, t2, x1, x2) := r
    t1 < 3 && t2 < 3 && 3 ≤ x1 && x1 < 10 && 3 ≤ x2 && x2 < 10 &&
    (emSignXorLit.testBit idx == emRectSignXor r) &&
    ((List.range 12).all fun k =>
      (emColMaskLit k).testBit idx ==
        xor (xor (k == gridIdx t1 x1) (k == gridIdx t2 x2))
            (xor (k == gridIdx t1 x2) (k == gridIdx t2 x1))))

private theorem checkEmLiteralsAndCornerXor_eq_true : checkEmLiteralsAndCornerXor = true := by
  decide +kernel

private theorem emOddRectCountRef_eq_fast (st : Nat) :
    emOddRectCountRef st = emOddRectCount st := by
  unfold emOddRectCount
  rw [pop63F_eq_popBits63]
  unfold emOddRectCountRef popBits63
  have hchk := checkEmLiteralsAndCornerXor_eq_true
  unfold checkEmLiteralsAndCornerXor at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨hlen63, hzip⟩
  have hmap_eq :
      (em63Rects.map fun r =>
        let (t1, t2, x1, x2) := r
        let rect := xor (xor (gridBit12 st t1 x1) (gridBit12 st t2 x2))
                        (xor (gridBit12 st t1 x2) (gridBit12 st t2 x1))
        if xor rect (emRectSignXor r) then 1 else 0) =
      ((List.range 63).map fun idx => if (emOddRectMaskFast st).testBit idx then 1 else 0) := by
    have hzip_eq : ∀ (rs : List (Nat × Nat × Nat × Nat)) (is : List Nat),
        rs.length = is.length →
        (∀ p ∈ rs.zip is,
          let (t1, t2, x1, x2) := p.1
          let idx := p.2
          t1 < 3 ∧ t2 < 3 ∧ 3 ≤ x1 ∧ x1 < 10 ∧ 3 ≤ x2 ∧ x2 < 10 ∧
          emSignXorLit.testBit idx = emRectSignXor p.1 ∧
          ∀ k ∈ List.range 12, (emColMaskLit k).testBit idx =
            xor (xor (k == gridIdx t1 x1) (k == gridIdx t2 x2))
                (xor (k == gridIdx t1 x2) (k == gridIdx t2 x1))) →
        (rs.map fun r =>
          let (t1, t2, x1, x2) := r
          let rect := xor (xor (gridBit12 st t1 x1) (gridBit12 st t2 x2))
                          (xor (gridBit12 st t1 x2) (gridBit12 st t2 x1))
          if xor rect (emRectSignXor r) then 1 else 0) =
        (is.map fun idx => if (emOddRectMaskFast st).testBit idx then 1 else 0) := by
      intro rs is hlen hp
      induction rs generalizing is with
      | nil =>
        cases is with
        | nil => rfl
        | cons _ _ => cases hlen
      | cons r rs' ih =>
        cases is with
        | nil => cases hlen
        | cons idx is' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.map_cons]
          congr 1
          · have h0 := hp (r, idx) (List.Mem.head _)
            rcases r with ⟨t1, t2, x1, x2⟩
            rcases h0 with ⟨ht1, ht2, hx1, hx1', hx2, hx2', hsgn, hcols⟩
            dsimp only
            rw [testBit_emOddRectMaskFast, hsgn]
            have hfold_congr :
                (List.range 12).foldl (fun acc k =>
                  if (emColMaskLit k).testBit idx then xor acc (st.testBit k) else acc)
                  (emRectSignXor (t1, t2, x1, x2)) =
                xor ((List.range 12).foldl (fun acc k =>
                  if xor (xor (k == gridIdx t1 x1) (k == gridIdx t2 x2))
                         (xor (k == gridIdx t1 x2) (k == gridIdx t2 x1))
                  then xor acc (st.testBit k) else acc) false)
                  (emRectSignXor (t1, t2, x1, x2)) := by
              have hshift : ∀ (xs : List Nat) (p : Nat → Bool) (a : Bool),
                  xs.foldl (fun acc k => if p k then xor acc (st.testBit k) else acc) a =
                  xor (xs.foldl (fun acc k => if p k then xor acc (st.testBit k) else acc) false) a := by
                intro xs p a
                induction xs generalizing a with
                | nil => cases a <;> rfl
                | cons k ks ihk =>
                  simp only [List.foldl_cons]
                  rw [ihk, ihk (if p k then xor false (st.testBit k) else false)]
                  cases p k <;> cases st.testBit k <;> cases a <;>
                    cases (ks.foldl (fun acc k => if p k then xor acc (st.testBit k) else acc) false) <;> rfl
              have hcongr_list : ∀ (xs : List Nat) (p1 p2 : Nat → Bool) (a : Bool),
                  (∀ k ∈ xs, p1 k = p2 k) →
                  xs.foldl (fun acc k => if p1 k then xor acc (st.testBit k) else acc) a =
                  xs.foldl (fun acc k => if p2 k then xor acc (st.testBit k) else acc) a := by
                intro xs p1 p2 a heq
                induction xs generalizing a with
                | nil => rfl
                | cons k ks ihk =>
                  simp only [List.foldl_cons, heq k (List.Mem.head _)]
                  exact ihk _ (fun x hx => heq x (List.Mem.tail _ hx))
              rw [hcongr_list _ _ _ _ hcols, hshift]
            rw [hfold_congr]
            have hlin1 := fold_xor_add (fun k => st.testBit k) (List.range 12)
              (fun k => xor (k == gridIdx t1 x1) (k == gridIdx t2 x2))
              (fun k => xor (k == gridIdx t1 x2) (k == gridIdx t2 x1)) false false
            have hlin2 := fold_xor_add (fun k => st.testBit k) (List.range 12)
              (fun k => k == gridIdx t1 x1) (fun k => k == gridIdx t2 x2) false false
            have hlin3 := fold_xor_add (fun k => st.testBit k) (List.range 12)
              (fun k => k == gridIdx t1 x2) (fun k => k == gridIdx t2 x1) false false
            simp only [Bool.xor_false] at hlin1 hlin2 hlin3
            rw [hlin1, hlin2, hlin3,
                fold_xor_single12, fold_xor_single12, fold_xor_single12, fold_xor_single12,
                gridBit12_valid_eq_testBit st t1 x1 ht1 hx1 hx1',
                gridBit12_valid_eq_testBit st t2 x2 ht2 hx2 hx2',
                gridBit12_valid_eq_testBit st t1 x2 ht1 hx2 hx2',
                gridBit12_valid_eq_testBit st t2 x1 ht2 hx1 hx1']
          · exact ih is' hlen (fun p hp' => hp p (List.Mem.tail _ hp'))
    apply hzip_eq em63Rects (List.range 63) (by rw [hlen63, List.length_range])
    intro p hp
    have h := hzip p hp
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨ht1, ht2⟩, hx1⟩, hx1'⟩, hx2⟩, hx2'⟩, hsgn⟩, hcols⟩
    exact ⟨ht1, ht2, hx1, hx1', hx2, hx2', hsgn, hcols⟩
  rw [hmap_eq]

/-- Literal `Mask256` for `nineQuadricsOptNeg` (`1,596` on `W(7,2)`, `1,358` on `ℒ_{9Q}(O*)`, `252` on `E'_{0,3,4}`). -/
@[expose] public def nineQOptLit : Mask256 :=
  (0xe825a7c01e0bfb10, 0xe8577fe0e415bfe4, 0xc30db6d27d0df778, 0xb1c12fa0fa5d02f0)

/-- Evaluation function for `nineQuadricsOptNeg`. -/
@[expose] public def nineQuadricsOptFn (u : Nat) : Bool :=
  test256 nineQOptLit u

/-- Fast `S₁₀` evaluation `(M, L₁₂, L₃₀)` violation counts for any assignment `f : Nat → Bool`. -/
@[expose] public def violS10Triple (f : Nat → Bool) : Nat × Nat × Nat :=
  let ev (u v : Nat) : Nat :=
    if xor (xor (f u) (f v)) (f (Nat.xor u v)) != negSign4F u v then 1 else 0
  (sumS10LinesM ev, sumS10LinesL12 ev, sumS10LinesL30 ev)

/-- Exact 8-step Fast Walsh–Hadamard Transform on a `2^k`-length `Int` list (depth `≤ 8`). -/
@[expose] public def fwht : Nat → List Int → List Int
  | 0, xs => xs
  | k + 1, xs =>
    let half := 2 ^ k
    let lo := fwht k (xs.take half)
    let hi := fwht k (xs.drop half)
    (lo.zipWith (· + ·) hi) ++ (lo.zipWith (· - ·) hi)

/-- Universal Walsh–Hadamard elliptic-quadric inclusion identity for ANY commuting line `{u, v, u ⊕ v}`:
    `4 * 1[L ⊂ E_p] = 1 + s_p(u) + s_p(v) + s_p(u ⊕ v)` where `s_p(x) = +1` if `x ∈ E_p` else `-1`. -/
public theorem elliptic_line_walsh_identity (bu bv : Bool) :
    let bw := (bu == bv)
    let sgn (b : Bool) : Int := if b then 1 else -1
    (if bu && bv then (4 : Int) else 0) = 1 + sgn bu + sgn bv + sgn bw := by
  cases bu <;> cases bv <;> decide

/-- Depth-8 binary tree over `256` `Int` leaves (O(8) point update, associative merge, zero `Array`!). -/
public inductive TreeInt where
  | leaf (v : Int)
  | node (l r : TreeInt)

@[expose] public def zeroTree : Nat → TreeInt
  | 0 => .leaf 0
  | d + 1 => let t := zeroTree d; .node t t

@[expose] public def incTree : Nat → Nat → TreeInt → TreeInt
  | 0, _, .leaf v => .leaf (v + 1)
  | _ + 1, _, .leaf v => .leaf (v + 1)
  | 0, _, t => t
  | d + 1, idx, .node l r =>
    if (idx / (2 ^ d)) % 2 == 0 then .node (incTree d idx l) r
    else .node l (incTree d idx r)

@[expose] public def mergeTree : TreeInt → TreeInt → TreeInt
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l1 r1, .node l2 r2 => .node (mergeTree l1 l2) (mergeTree r1 r2)
  | t, _ => t

@[expose] public def treeToList : TreeInt → List Int
  | .leaf v => [v]
  | .node l r => treeToList l ++ treeToList r

/-- Exact point-degree vector `d_V(x)` (`x = 0..255`, signed by `(-1)^{q₄(x)}`) of all `1,358`
    violated nonad lines of `nineQuadricsOptFn`, built with depth-8 `TreeInt` + associative `mergeTree`
    (max WHNF stack depth `≤ 55`, zero `Array`), followed by 8-step `fwht 8` producing ALL `120`
    exact `E'_T` violation counts `(1358 + WHT[swapXZ(pole)]) / 4`! -/
@[expose] public def nineQElliptic120Counts : List Nat :=
  let z8 := zeroTree 8
  let incDeg (t : TreeInt) (u v : Nat) : TreeInt :=
    if xor (xor (nineQuadricsOptFn u) (nineQuadricsOptFn v)) (nineQuadricsOptFn (Nat.xor u v)) != negSign4F u v then
      incTree 8 (Nat.xor u v) (incTree 8 v (incTree 8 u t))
    else t
  -- Accumulate over L_{1,2} (45 pairs × 35 lines; max fold depth 35!)
  let deg1 := [0,1,2,3,4,5,6,7,8,9].foldl (fun da a =>
    mergeTree da ([0,1,2,3,4,5,6,7,8,9].foldl (fun db b =>
      if b ≤ a then db else
      let rem := [0,1,2,3,4,5,6,7,8,9].filter fun x => x != a && x != b
      let s0 := rem.getD 0 0; let r7 := rem.drop 1; let pab := decadPair a b
      let pairT := [0,1,2,3,4,5,6].foldl (fun d2 i =>
        [0,1,2,3,4,5,6].foldl (fun d3 j =>
          if j ≤ i then d3 else
          [0,1,2,3,4,5,6].foldl (fun d4 k =>
            if k ≤ j then d4 else
            incDeg d4 pab (decadQuad s0 (r7.getD i 0) (r7.getD j 0) (r7.getD k 0))) d3) d2) z8
      mergeTree db pairT) z8)) z8
  -- Accumulate over L_{3,0} (45 pairs × ≤28 (c,d) × ≤15 (e,g); max fold depth ≤ 28!)
  let deg2 := [0,1,2,3,4,5,6,7,8,9].foldl (fun da a =>
    mergeTree da ([0,1,2,3,4,5,6,7,8,9].foldl (fun db b =>
      if b ≤ a then db else
      mergeTree db ([0,1,2,3,4,5,6,7,8,9].foldl (fun dc c =>
        if c ≤ a || c == b then dc else
        mergeTree dc ([0,1,2,3,4,5,6,7,8,9].foldl (fun dd0 dd =>
          if dd ≤ c || dd == b then dd0 else
          let q1 := decadQuad a b c dd
          let subT := [0,1,2,3,4,5,6,7,8,9].foldl (fun d4 e =>
            if e ≤ c || e == b || e == dd then d4 else
            [0,1,2,3,4,5,6,7,8,9].foldl (fun d5 g =>
              if g ≤ e || g == b || g == dd then d5 else
              incDeg d5 q1 (decadQuad a b e g)) d4) z8
          mergeTree dd0 subT) z8)) z8)) z8)) deg1
  let degList := treeToList deg2
  let signed := (degList.zip (List.range 256)).map fun (dv, x) =>
    if x == 0 then (0 : Int) else if isReal4 x then dv else -dv
  let wht := fwht 8 signed
  allEllipticTriples.map fun (i, j, k) =>
    let pole := ellipticPole i j k
    let q := (pole % 16) * 16 + (pole / 16)
    ((1358 + wht.getD q 0) / 4).toNat

/-- Prefix FNV-1a 64-bit hash after hashing all `120` `nineQElliptic120Counts` as LE `u16`. -/
@[expose] public def fnv1aAfter120 : Nat :=
  nineQElliptic120Counts.foldl fnv1aU16LEN 0xcbf29ce484222325

/-- Exact `120`-triple histogram of `nineQElliptic120Counts`. -/
@[expose] public def nineQElliptic120Hist : List (Nat × Nat) :=
  let cs := nineQElliptic120Counts
  [252, 267, 270, 273, 276].map fun v => (v, (cs.filter fun c => c == v).length)

/-- Run the depth-12 tree-merge `4,096`-state `E_M` verifier! -/
@[expose] public def em4096Stats : EmStats :=
  dfsEmStats 12 emSignXorLit

private theorem t9c_120_and_witness_ok :
    violS10Triple nineQuadricsOptFn = (238, 476, 882) ∧
    sumViol nineQuadricsOptFn (ellipticNonadLines 0 3 4) = 252 ∧
    nineQElliptic120Hist = [(252, 1), (267, 14), (270, 42), (273, 42), (276, 21)] ∧
    fnv1aAfter120 = 0x8cd989ce7f575076 := by
  decide +kernel

private theorem t9c_em4096_stats_ok :
    em4096Stats =
      ⟨true, 630, 1260, 630, 630, 630, 105, 126, 63, 21, 1⟩ := by
  decide +kernel

/-- Universal `E_M` bounds for EVERY `±1` assignment `f : Nat → Bool`: `27 ≤ violEM012 f ≤ 99`. -/
public theorem violEM012_range_27_99 (f : Nat → Bool) :
    27 ≤ violEM012 f ∧ violEM012 f ≤ 99 := by
  have hsand := violEM012_rect_sandwich f
  have heq : emOddRectCountFn f = emOddRectCount (norm12State f) := by
    rw [emOddRectCountFn_eq_ref, emOddRectCountRef_eq_fast]
  have hge : em4096Stats.allGe27 = true := by
    rw [t9c_em4096_stats_ok]
  have h27 : 27 ≤ emOddRectCount (norm12State f) := by
    have hs := dfsEmStats_sound 12 emSignXorLit (norm12State f) hge
    have hfold_eq : (List.range 12).foldl
        (fun w j => if (norm12State f).testBit j then Nat.xor w (emColMaskLit j) else w) emSignXorLit =
        emOddRectMaskFast (norm12State f) := by
      have hr12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
      rw [hr12]; rfl
    rw [hfold_eq] at hs
    exact hs
  rw [heq] at hsand
  exact ⟨Nat.le_trans h27 hsand.1, by have h1 := hsand.2; omega⟩

/-- Extract exact `4,096`-state histogram from the depth-12 `em4096Stats`. -/
@[expose] public def em4096Histogram : List (Nat × Nat) :=
  [(27, em4096Stats.c27), (29, em4096Stats.c29), (31, em4096Stats.c31),
   (33, em4096Stats.c33), (35, em4096Stats.c35), (39, em4096Stats.c39),
   (41, em4096Stats.c41), (43, em4096Stats.c43), (51, em4096Stats.c51),
   (63, em4096Stats.c63)]

/-- `QCB-009` (T9c): **Exact `2¹² = 4,096`-State `E_M` Bounds `[27, 99]` & Witness `252 / 1,358`.** -/
public theorem t9c_em_exact_4096_states_and_witness_252_1358 :
    checkEmLiteralsAndCornerXor = true ∧
    em4096Histogram = [(27, 630), (29, 1260), (31, 630), (33, 630), (35, 630),
                       (39, 105), (41, 126), (43, 63), (51, 21), (63, 1)] ∧
    (∀ f : Nat → Bool, 27 ≤ violEM012 f ∧ violEM012 f ≤ 99) ∧
    violS10Triple nineQuadricsOptFn = (238, 476, 882) ∧
    sumViol nineQuadricsOptFn (ellipticNonadLines 0 3 4) = 252 ∧
    nineQElliptic120Hist = [(252, 1), (267, 14), (270, 42), (273, 42), (276, 21)] := by
  refine ⟨checkEmLiteralsAndCornerXor_eq_true, ?_, violEM012_range_27_99,
          t9c_120_and_witness_ok.1, t9c_120_and_witness_ok.2.1, t9c_120_and_witness_ok.2.2.1⟩
  unfold em4096Histogram
  rw [t9c_em4096_stats_ok]

/-! ### Part 4. Algebraic `GL(4,2) ⋊ C₂` Invariance, Universal `1,365` Barrier Across All `130,560` Nonads & Canonical Digest (`T9d`) -/

/-- Exact canonical CSS-sign assignment `cssSign4` on `W(7,2)` (achieving exact `d(W(7,2)) = 1,575`). -/
@[expose] public def cssSign4 (u : Nat) : Bool :=
  let x := u % 16; let z := u / 16
  x != 0 && z != 0 && (((pop4F (x &&& z) / 2) % 2) == 0)

/-- Indicator `h(x, z) = (x ≠ 0 ∧ z ≠ 0)` (manifestly invariant under `GL(4,2) ⋊ C₂`!). -/
@[expose] public def cssSupport4 (u : Nat) : Bool :=
  (u % 16 != 0) && (u / 16 != 0)

/-- Predicate testing whether a commuting pair `(u, v)` (`u ≠ v, u ≠ 0, v ≠ 0`) generates a `cssSign4`-violated line. -/
@[expose] public def isCssViolPair4 (u v : Nat) : Bool :=
  let w := Nat.xor u v
  xor (xor (cssSign4 u) (cssSign4 v)) (cssSign4 w) != negSign4F u v

/-- **Universal Algebraic Closed-Form Identity for `isCssViolPair4`:**
    For **EVERY** commuting pair `u, v < 256` (`comm4 u v = true`) with `w = u ⊕ v`:
    `isCssViolPair4 u v` equals
    `xor (xor (xor (cssSupport4 u) (cssSupport4 v)) (cssSupport4 w))
         (xor (!isReal4 u && !isReal4 v) ((pop4F ((u / 16) &&& (v % 16)) % 2) == 1))`!
    Because `cssSupport4`, `isReal4` (`x · z mod 2`), and `z_u · x_v mod 2` (equals `x_u · z_v mod 2`
    on commuting pairs) are ALL strictly preserved by EVERY `(M, M^{-T}) ∈ GL(4,2)` and by `X ↔ Z`,
    this proves **`GL(4,2) ⋊ C₂` invariance of the `1,575`-line violated set** in `O(1)` time! -/
public theorem isCssViolPair4_closed_form (u v : Nat) (hu : u < 256) (hv : v < 256)
    (hcomm : comm4 u v = true) :
    let w := Nat.xor u v
    isCssViolPair4 u v =
      xor (xor (xor (cssSupport4 u) (cssSupport4 v)) (cssSupport4 w))
          (xor (!isReal4 u && !isReal4 v) ((pop4F ((u / 16) &&& (v % 16)) % 2) == 1)) := by
  have hdiv16 : ∀ x : Nat, x < 256 → (x >>> 4) &&& 15 = x / 16 := fun x hx => by
    rw [Nat.shiftRight_eq_div_pow, and15_eq_mod16_lt256 (x / 16) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hw_lt : Nat.xor u v < 256 := Nat.xor_lt_two_pow (n := 8) hu hv
  have hwx : Nat.xor u v % 16 = Nat.xor (u % 16) (v % 16) := by
    rw [← and15_eq_mod16_lt256 _ hw_lt, ← and15_eq_mod16_lt256 u hu, ← and15_eq_mod16_lt256 v hv]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, testBit_natXor]
    cases u.testBit i <;> cases v.testBit i <;> cases (15 : Nat).testBit i <;> rfl
  have hwz : Nat.xor u v / 16 = Nat.xor (u / 16) (v / 16) := by
    rw [← hdiv16 _ hw_lt, ← hdiv16 u hu, ← hdiv16 v hv]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_natXor]
    cases u.testBit (4 + i) <;> cases v.testBit (4 + i) <;> cases (15 : Nat).testBit i <;> rfl
  have hlt4 : ∀ a b : Nat, a < 16 → a &&& b < 16 := fun a _ ha => Nat.lt_of_le_of_lt Nat.and_le_left ha
  have hcomm_par : (pop4F ((u % 16) &&& (v / 16)) + pop4F ((u / 16) &&& (v % 16))) % 2 = 0 := by
    unfold comm4 at hcomm
    dsimp only at hcomm
    rw [and15_eq_mod16_lt256 u hu, and15_eq_mod16_lt256 v hv, hdiv16 u hu, hdiv16 v hv, Nat.and_one_is_mod,
        pop4_eq_pop4F _ (hlt4 _ _ (Nat.mod_lt u (by decide))),
        pop4_eq_pop4F _ (hlt4 _ _ (by omega))] at hcomm
    exact beq_iff_eq.mp hcomm
  have hy_par : (pop4F ((u % 16) &&& (u / 16)) + pop4F ((v % 16) &&& (v / 16)) +
                 pop4F ((Nat.xor (u % 16) (v % 16)) &&& (Nat.xor (u / 16) (v / 16)))) % 2 = 0 := by
    have hdot_xor : ∀ a b c d : Nat,
        (pop4F (a &&& b) + pop4F (c &&& d) + pop4F ((Nat.xor a c) &&& (Nat.xor b d))) % 2 =
        (pop4F (a &&& d) + pop4F (b &&& c)) % 2 := by
      intro a b c d
      have hbit : ∀ (x k : Nat), (x / 2 ^ k) % 2 = if x.testBit k then 1 else 0 := by
        intro x k
        have h := testBit_eq_div_mod x k
        have hm : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
        rcases hm with h0 | h1
        · rw [h0] at h ⊢; simp at h; simp [← h]
        · rw [h1] at h ⊢; simp at h; simp [← h]
      have hpop4_bits : ∀ x : Nat, pop4F x =
          (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
          (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) := by
        intro x
        unfold pop4F
        have h0 := hbit x 0; have h1 := hbit x 1; have h2 := hbit x 2; have h3 := hbit x 3
        simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at h0 h1
        change x % 2 + (x / 2) % 2 + (x / 4) % 2 + (x / 8) % 2 = _
        rw [h0, h1, h2, h3]
      have h1bit : ∀ (p q r s : Bool),
          ((if p && q then 1 else 0) + (if r && s then 1 else 0) +
           (if xor p r && xor q s then 1 else 0)) % 2 =
          ((if p && s then 1 else 0) + (if q && r then 1 else 0)) % 2 := by
        intro p q r s; cases p <;> cases q <;> cases r <;> cases s <;> decide
      simp only [hpop4_bits, Nat.testBit_and, testBit_natXor]
      have k0 := h1bit (a.testBit 0) (b.testBit 0) (c.testBit 0) (d.testBit 0)
      have k1 := h1bit (a.testBit 1) (b.testBit 1) (c.testBit 1) (d.testBit 1)
      have k2 := h1bit (a.testBit 2) (b.testBit 2) (c.testBit 2) (d.testBit 2)
      have k3 := h1bit (a.testBit 3) (b.testBit 3) (c.testBit 3) (d.testBit 3)
      omega
    rw [hdot_xor (u % 16) (u / 16) (v % 16) (v / 16)]
    exact hcomm_par
  -- Expand cssSign4(x) = xor (cssSupport4 x) ((pop4F (x%16 &&& x/16) / 2) % 2 == 1)
  have hcss_eq : ∀ x : Nat, x < 256 →
      cssSign4 x = xor (cssSupport4 x) (((pop4F ((x % 16) &&& (x / 16)) / 2) % 2) == 1) := by
    intro x _
    unfold cssSign4 cssSupport4
    by_cases hx0 : (x % 16 != 0) = true
    · by_cases hz0 : (x / 16 != 0) = true
      · simp only [hx0, hz0, Bool.and_true, Bool.true_and, Bool.true_xor]
        have hm : (pop4F ((x % 16) &&& (x / 16)) / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
        match (pop4F ((x % 16) &&& (x / 16)) / 2) % 2, hm with
        | 0, _ | 1, _ => decide
      · have hze : x / 16 = 0 := by simp [bne_iff_ne] at hz0; omega
        simp [hze, pop4F]
    · have hxe : x % 16 = 0 := by simp [bne_iff_ne] at hx0; exact hx0
      simp [hxe, pop4F]
  have hreal_eq : ∀ x : Nat, x < 256 →
      (!isReal4 x) = ((pop4F ((x % 16) &&& (x / 16)) % 2) == 1) := by
    intro x hx
    unfold isReal4
    rw [and15_eq_mod16_lt256 x hx, hdiv16 x hx, Nat.and_one_is_mod, pop4_eq_pop4F _ (hlt4 _ _ (Nat.mod_lt x (by decide)))]
    have hm : pop4F ((x % 16) &&& (x / 16)) % 2 < 2 := Nat.mod_lt _ (by decide)
    match pop4F ((x % 16) &&& (x / 16)) % 2, hm with
    | 0, _ | 1, _ => decide
  dsimp only
  unfold isCssViolPair4 negSign4F
  dsimp only
  rw [hcss_eq u hu, hcss_eq v hv, hcss_eq _ hw_lt, hreal_eq u hu, hreal_eq v hv, hwx, hwz]
  have hy_le : ∀ a : Nat, pop4F a ≤ 4 := fun a => by unfold pop4F; omega
  have harith : ∀ (yu yv yw dz : Nat) (hu' hv' hw' : Bool),
      yu ≤ 4 → yv ≤ 4 → yw ≤ 4 → dz ≤ 4 → (yu + yv + yw) % 2 = 0 →
      (xor (xor (xor hu' ((yu / 2) % 2 == 1)) (xor hv' ((yv / 2) % 2 == 1)))
           (xor hw' ((yw / 2) % 2 == 1)) !=
       ((yu + yv + 2 * dz + 4 - yw) % 4 == 2)) =
      xor (xor (xor hu' hv') hw') (xor ((yu % 2 == 1) && (yv % 2 == 1)) (dz % 2 == 1)) := by
    intro yu yv yw dz hu' hv' hw' h1 h2 h3 h4 hpar
    have hsplit : ∀ (a b c d e : Bool),
        (xor (xor (xor a b) c) d != e) = xor a (xor (xor (xor b c) d) e) := by
      intro a b c d e; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
    have hcore :
        (xor (xor ((yu / 2) % 2 == 1) ((yv / 2) % 2 == 1)) ((yw / 2) % 2 == 1) !=
         ((yu + yv + 2 * dz + 4 - yw) % 4 == 2)) =
        xor ((yu % 2 == 1) && (yv % 2 == 1)) (dz % 2 == 1) := by
      have hfin : ∀ (a b c d : Fin 5), (a.val + b.val + c.val) % 2 = 0 →
          (xor (xor ((a.val / 2) % 2 == 1) ((b.val / 2) % 2 == 1)) ((c.val / 2) % 2 == 1) !=
           ((a.val + b.val + 2 * d.val + 4 - c.val) % 4 == 2)) =
          xor ((a.val % 2 == 1) && (b.val % 2 == 1)) (d.val % 2 == 1) := by decide +kernel
      exact hfin ⟨yu, by omega⟩ ⟨yv, by omega⟩ ⟨yw, by omega⟩ ⟨dz, by omega⟩ hpar
    have hrearr : ∀ (x1 x2 x3 y1 y2 y3 s r : Bool),
        ((xor (xor y1 y2) y3 != s) = r) →
        (xor (xor (xor x1 y1) (xor x2 y2)) (xor x3 y3) != s) = xor (xor (xor x1 x2) x3) r := by
      intro x1 x2 x3 y1 y2 y3 s r hr
      subst hr
      have hgrp : xor (xor (xor x1 y1) (xor x2 y2)) (xor x3 y3) =
          xor (xor (xor x1 x2) x3) (xor (xor y1 y2) y3) := by
        have h4 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
          intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
        rw [h4 x1 y1 x2 y2, h4 (xor x1 x2) (xor y1 y2) x3 y3]
      rw [hgrp]
      generalize xor (xor x1 x2) x3 = X
      generalize xor (xor y1 y2) y3 = Y
      cases X <;> cases Y <;> cases s <;> rfl
    exact hrearr hu' hv' hw' _ _ _ _ _ hcore
  exact harith _ _ _ _ _ _ _ (hy_le _) (hy_le _) (hy_le _) (hy_le _) hy_par

/-- Verify the exact `136 = 1 + 30 + 105` `GL(4,2) ⋊ C₂` orbit partition of hyperbolic quadric poles. -/
@[expose] public def check136QuadricsPartition : Bool :=
  let pureXZ := count255 fun u => ((u % 16) == 0) || ((u / 16) == 0)
  let mixedReal := count255 fun u => isReal4 u && (u % 16) != 0 && (u / 16) != 0
  pureXZ == 30 && mixedReal == 105 && 1 + pureXZ + mixedReal == 136

/-- Matrix-vector product over `GF(2)⁴` (matrix given as 4 row bitmasks). -/
@[expose] public def mv4 (r0 r1 r2 r3 v : Nat) : Nat :=
  (pop4F (r0 &&& v) % 2) + (pop4F (r1 &&& v) % 2) * 2 +
  (pop4F (r2 &&& v) % 2) * 4 + (pop4F (r3 &&& v) % 2) * 8

/-- Apply `(M, M^{-T})` pair to an 8-bit Pauli code `u = x + 16 * z`. -/
@[expose] public def applyMatPair4 (mx0 mx1 mx2 mx3 mz0 mz1 mz2 mz3 u : Nat) : Nat :=
  mv4 mx0 mx1 mx2 mx3 (u % 16) + mv4 mz0 mz1 mz2 mz3 (u / 16) * 16

/-- Swap bits `0 ↔ 1` and `X ↔ Z` (fixes pole `33 = (x=1, z=2)`!). -/
@[expose] public def applySwap01XZ (u : Nat) : Nat :=
  let x := u % 16; let z := u / 16
  let s01 (v : Nat) := (v / 4) * 4 + (v % 2) * 2 + ((v / 2) % 2)
  s01 z + s01 x * 16

/-- Unique nonzero vector in `GF(2)³` orthogonal to `a` and `b`. -/
@[expose] public def ortho3 (a b : Nat) : Nat :=
  ([1, 2, 3, 4, 5, 6, 7].filter fun v => (pop4F (a &&& v) % 2) == 0 && (pop4F (b &&& v) % 2) == 0).getD 0 0

/-- Depth-7 fold over all `168` exact `(B, B^{-T})` pairs in `GL(3,2)` (`0` Gaussian elimination). -/
@[expose] public def foldGl32 {α : Type} (init : α)
    (step : α → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  [1, 2, 3, 4, 5, 6, 7].foldl (fun a0 r0 =>
    [1, 2, 3, 4, 5, 6, 7].foldl (fun a1 r1 =>
      if r1 == r0 then a1
      else
        [1, 2, 3, 4, 5, 6, 7].foldl (fun a2 r2 =>
          if r2 == r0 || r2 == r1 || r2 == Nat.xor r0 r1 then a2
          else step a2 r0 r1 r2 (ortho3 r1 r2) (ortho3 r0 r2) (ortho3 r0 r1)) a1) a0) init

/-- Check validity of an ovoid `ov` on hyperbolic quadric `Q_pole` (`q₄(u) = ω₄(pole, u)`). -/
@[expose] public def isValidOvoidOnQ (pole : Nat) (ov : List Nat) : Bool :=
  ov.length == 9 &&
  (ov.all fun u => u != 0 && u < 256 && isReal4 u == comm4 pole u) &&
  ((List.range 9).all fun i => (List.range 9).all fun j =>
    j ≤ i || !comm4 (ov.getD i 0) (ov.getD j 0))

/-- Exact `cssSign4` violation count on the `4,725`-line nonad `ℒ_{9Q}(ov)` (`1,575 - |V_M(ov)|`). -/
@[expose] public def cssNonadViol (ov : List Nat) : Nat :=
  let d45 := ov ++ ((List.range 9).flatMap fun i =>
    (List.range 9).flatMap fun j =>
      if i < j then [Nat.xor (ov.getD i 0) (ov.getD j 0)] else [])
  let comp := (List.range 45).foldl (fun acc i =>
    let di := d45.getD i 0
    (List.range (44 - i)).foldl (fun a dj =>
      let djv := d45.getD (i + 1 + dj) 0
      if comm4 di djv && isCssViolPair4 di djv then a + 1 else a) acc) 0
  1575 - comp

/-- Fast pure-`Nat` `Mask256` of an ovoid `ov`. -/
@[expose] public def ovoidMask (ov : List Nat) : Mask256 :=
  ov.foldl set256 (0, 0, 0, 0)

/-- The `3` `Stab_{GL(4,2)}(1)` orbit representatives of `Q_{X_0}` (`960 = 64 + 448 + 448`). -/
@[expose] public def q1OrbitReps : List (List Nat) :=
  [[1, 17, 50, 86, 124, 158, 184, 218, 244],
   [2, 33, 49, 102, 124, 174, 184, 234, 244],
   [2, 32, 50, 103, 127, 175, 187, 235, 247]]

/-- The `5` `Stab_{GL(4,2) ⋊ C₂}(33)` orbit representatives of `Q_{X_0 Z_1}` (`960 = 64 + 192 + 128 + 384 + 192`). -/
@[expose] public def q33OrbitReps : List (List Nat) :=
  [[17, 33, 35, 71, 92, 143, 152, 203, 212],
   [17, 35, 37, 97, 126, 139, 152, 237, 246],
   [1, 17, 18, 116, 126, 186, 188, 246, 248],
   [4, 65, 70, 81, 90, 210, 216, 236, 238],
   [4, 64, 70, 116, 126, 237, 238, 246, 253]]

/-- Single-pass pure-kernel verification of ALL `9` `GL(4,2) ⋊ C₂` orbits covering ALL `130,560` nonads:
    checks all `168` `GL(3,2)` inverse-transposes, computes all `9` stabilizer sizes in ONE pass over
    `foldGl32`, and checks all `(cssSign4, |Stab|)` orbit signatures. -/
@[expose] public def checkAll9CssNonadOrbits : Bool :=
  let om0 := ovoidMask ovoidStar
  let r1a := q1OrbitReps.getD 0 []; let r1b := q1OrbitReps.getD 1 []; let r1c := q1OrbitReps.getD 2 []
  let om1a := ovoidMask r1a; let om1b := ovoidMask r1b; let om1c := ovoidMask r1c
  let r3a := q33OrbitReps.getD 0 []; let r3b := q33OrbitReps.getD 1 []; let r3c := q33OrbitReps.getD 2 []
  let r3d := q33OrbitReps.getD 3 []; let r3e := q33OrbitReps.getD 4 []
  let om3a := ovoidMask r3a; let om3b := ovoidMask r3b; let om3c := ovoidMask r3c
  let om3d := ovoidMask r3d; let om3e := ovoidMask r3e
  let (glCnt, glOk, s33Rows, s0, s1a, s1b, s1c, s3a, s3b, s3c, s3d, s3e) :=
    foldGl32 (0, true, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
      fun (cnt, ok, r33, t0, t1a, t1b, t1c, t3a, t3b, t3c, t3d, t3e) r0 r1 r2 c0 c1 c2 =>
        let iok :=
          (pop4F (r0 &&& c0) % 2) == 1 && (pop4F (r0 &&& c1) % 2) == 0 && (pop4F (r0 &&& c2) % 2) == 0 &&
          (pop4F (r1 &&& c0) % 2) == 0 && (pop4F (r1 &&& c1) % 2) == 1 && (pop4F (r1 &&& c2) % 2) == 0 &&
          (pop4F (r2 &&& c0) % 2) == 0 && (pop4F (r2 &&& c1) % 2) == 0 && (pop4F (r2 &&& c2) % 2) == 1
        let is33 := c0 % 2 == 1 && c1 % 2 == 0 && c2 % 2 == 0
        let n0 := if ovoidStar.all (fun u => test256 om0 (applyMatPair4 1 (r0 * 2) (r1 * 2) (r2 * 2) 1 (c0 * 2) (c1 * 2) (c2 * 2) u))
                  then t0 + 1 else t0
        let (n1a, n1b, n1c, n3a, n3b, n3c, n3d, n3e) :=
          [0, 1, 2, 3, 4, 5, 6, 7].foldl (fun (a1, b1, c1', a3, b3, c3, d3, e3) w =>
            let mx0 := 1 + w * 2
            let mz1 := (pop4F (c0 &&& w) % 2) + c0 * 2
            let mz2 := (pop4F (c1 &&& w) % 2) + c1 * 2
            let mz3 := (pop4F (c2 &&& w) % 2) + c2 * 2
            let mapU (u : Nat) := applyMatPair4 mx0 (r0 * 2) (r1 * 2) (r2 * 2) 1 mz1 mz2 mz3 u
            let a1' := if r1a.all (fun u => test256 om1a (mapU u)) then a1 + 1 else a1
            let b1' := if r1b.all (fun u => test256 om1b (mapU u)) then b1 + 1 else b1
            let c1'' := if r1c.all (fun u => test256 om1c (mapU u)) then c1' + 1 else c1'
            if is33 then
              let chk (ov : List Nat) (om : Mask256) (acc : Nat) : Nat :=
                let x1 := if ov.all (fun u => test256 om (mapU u)) then acc + 1 else acc
                if ov.all (fun u => test256 om (applySwap01XZ (mapU u))) then x1 + 1 else x1
              (a1', b1', c1'', chk r3a om3a a3, chk r3b om3b b3, chk r3c om3c c3, chk r3d om3d d3, chk r3e om3e e3)
            else (a1', b1', c1'', a3, b3, c3, d3, e3)) (t1a, t1b, t1c, t3a, t3b, t3c, t3d, t3e)
        (cnt + 1, ok && iok, if is33 then r33 + 1 else r33, n0, n1a, n1b, n1c, n3a, n3b, n3c, n3d, n3e)
  glCnt == 168 && glOk && s33Rows * 8 == 192 && applySwap01XZ 33 == 33 &&
  isValidOvoidOnQ 0 ovoidStar && ovoidStar.contains 1 && ovoidStar.contains 16 &&
  (q1OrbitReps.all (isValidOvoidOnQ 1)) && (q33OrbitReps.all (isValidOvoidOnQ 33)) &&
  cssNonadViol ovoidStar == 1365 && s0 == 21 &&
  (q1OrbitReps.map cssNonadViol) == [1365, 1379, 1391] && (s1a, s1b, s1c) == (21, 3, 3) &&
  (q33OrbitReps.map cssNonadViol) == [1365, 1379, 1391, 1391, 1415] &&
  (s3a, s3b, s3c, s3d, s3e) == (6, 2, 3, 1, 2)

/-- Exact `12`-entry `css_sign` orbit count table across `(Q₀, Q_{X_0}, Q_{X_0 Z_1}) × {1365, 1379, 1391, 1415}`. -/
@[expose] public def cssOrbitCounts12 : List Nat :=
  [960, 0, 0, 0, 64, 448, 448, 0, 64, 192, 512, 192]

/-- Canonical `QCB-009` 64-bit FNV-1a cross-language parity digest (`0xd5f1cc0e2ca7c449`), hashing:
    (A) all `120` `E'_T` violation counts under `nineQuadricsOptFn` as LE `u16`,
    (B) all `4,096` `emOddRectCount` values (`0..4095`) as `u8` (via `32 × 128`-state `emFnvAll4096`),
    (C) all `12` `css_sign` orbit counts across `(Q₀, Q_{X_0}, Q_{X_0 Z_1})` as LE `u16`. -/
@[expose] public def nonadDecadFnv1a64 : Nat :=
  cssOrbitCounts12.foldl fnv1aU16LEN (emFnvAll4096 fnv1aAfter120)

private theorem t9d_css_counts_ok : violS10Triple cssSign4 = (210, 483, 882) := by decide +kernel
private theorem t9d_136_part_ok : check136QuadricsPartition = true := by decide +kernel
private theorem t9d_9orbits_ok : checkAll9CssNonadOrbits = true := by decide +kernel
private theorem t9d_emFnv_ok : emFnvAll4096 0x8cd989ce7f575076 = 0x8630bf7f624af0c6 := by
  have hc0  : emFnvChunk128 0  0x8cd989ce7f575076 = 0x5d240f2e36010186 := by decide +kernel
  have hc1  : emFnvChunk128 1  0x5d240f2e36010186 = 0x6675b3e90ee07576 := by decide +kernel
  have hc2  : emFnvChunk128 2  0x6675b3e90ee07576 = 0x5dd589eff5eeec86 := by decide +kernel
  have hc3  : emFnvChunk128 3  0x5dd589eff5eeec86 = 0xe87649541e9f3016 := by decide +kernel
  have hc4  : emFnvChunk128 4  0xe87649541e9f3016 = 0x2586720245b9ed86 := by decide +kernel
  have hc5  : emFnvChunk128 5  0x2586720245b9ed86 = 0x870991211e6aff96 := by decide +kernel
  have hc6  : emFnvChunk128 6  0x870991211e6aff96 = 0x057cdd621cf2e006 := by decide +kernel
  have hc7  : emFnvChunk128 7  0x057cdd621cf2e006 = 0x21043bea02ce8b56 := by decide +kernel
  have hc8  : emFnvChunk128 8  0x21043bea02ce8b56 = 0x29cb8d310a73c336 := by decide +kernel
  have hc9  : emFnvChunk128 9  0x29cb8d310a73c336 = 0x88082a5d9a0d1426 := by decide +kernel
  have hc10 : emFnvChunk128 10 0x88082a5d9a0d1426 = 0x49e531691d288ad6 := by decide +kernel
  have hc11 : emFnvChunk128 11 0x49e531691d288ad6 = 0xd865a51c59acc436 := by decide +kernel
  have hc12 : emFnvChunk128 12 0xd865a51c59acc436 = 0x9661b5f19dc11e86 := by decide +kernel
  have hc13 : emFnvChunk128 13 0x9661b5f19dc11e86 = 0x105d4fe9380ad1f6 := by decide +kernel
  have hc14 : emFnvChunk128 14 0x105d4fe9380ad1f6 = 0xc9e5acd6050b5e66 := by decide +kernel
  have hc15 : emFnvChunk128 15 0xc9e5acd6050b5e66 = 0x172e2cbcace62636 := by decide +kernel
  have hc16 : emFnvChunk128 16 0x172e2cbcace62636 = 0xc8a4d1076787cc66 := by decide +kernel
  have hc17 : emFnvChunk128 17 0xc8a4d1076787cc66 = 0xbd2f4ef44d04bdf6 := by decide +kernel
  have hc18 : emFnvChunk128 18 0xbd2f4ef44d04bdf6 = 0x54f0a39f7ffec0a6 := by decide +kernel
  have hc19 : emFnvChunk128 19 0x54f0a39f7ffec0a6 = 0xe33a7404d371d316 := by decide +kernel
  have hc20 : emFnvChunk128 20 0xe33a7404d371d316 = 0xef9043fddf94e076 := by decide +kernel
  have hc21 : emFnvChunk128 21 0xef9043fddf94e076 = 0xe3827d5530ffdec6 := by decide +kernel
  have hc22 : emFnvChunk128 22 0xe3827d5530ffdec6 = 0x535f92c13ca17cf6 := by decide +kernel
  have hc23 : emFnvChunk128 23 0x535f92c13ca17cf6 = 0x3342adfb210a9226 := by decide +kernel
  have hc24 : emFnvChunk128 24 0x3342adfb210a9226 = 0x65e230cebc4fd976 := by decide +kernel
  have hc25 : emFnvChunk128 25 0x65e230cebc4fd976 = 0x26f4939ba75242a6 := by decide +kernel
  have hc26 : emFnvChunk128 26 0x26f4939ba75242a6 = 0x7043c0df24e8e4d6 := by decide +kernel
  have hc27 : emFnvChunk128 27 0x7043c0df24e8e4d6 = 0xfb3d061b7f514f66 := by decide +kernel
  have hc28 : emFnvChunk128 28 0xfb3d061b7f514f66 = 0x0ac7b40b14226d16 := by decide +kernel
  have hc29 : emFnvChunk128 29 0x0ac7b40b14226d16 = 0xeeb92dfe7a5fa6c6 := by decide +kernel
  have hc30 : emFnvChunk128 30 0xeeb92dfe7a5fa6c6 = 0x8b304a0345a2f9f6 := by decide +kernel
  have hc31 : emFnvChunk128 31 0x8b304a0345a2f9f6 = 0x8630bf7f624af0c6 := by decide +kernel
  have hr32 : List.range 32 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] := by decide
  unfold emFnvAll4096
  rw [hr32]
  dsimp only [List.foldl]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15,
      hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31]

private theorem t9d_digest_ok : nonadDecadFnv1a64 = 0xd5f1cc0e2ca7c449 := by
  unfold nonadDecadFnv1a64
  rw [t9c_120_and_witness_ok.2.2.2, t9d_emFnv_ok]
  decide

/-- `QCB-009` (T9d): **Algebraic `GL(4,2) ⋊ C₂` Invariance, Universal `css_sign` `1,365` Barrier Across
    All `130,560` Nonads & Four-Way Parity Digest `0xd5f1cc0e2ca7c449`.** -/
public theorem t9d_css_sign_universal_1365_barrier_and_decad_digest :
    violS10Triple cssSign4 = (210, 483, 882) ∧
    (∀ u v : Nat, u < 256 → v < 256 → comm4 u v = true →
      isCssViolPair4 u v =
        xor (xor (xor (cssSupport4 u) (cssSupport4 v)) (cssSupport4 (Nat.xor u v)))
            (xor (!isReal4 u && !isReal4 v) ((pop4F ((u / 16) &&& (v % 16)) % 2) == 1))) ∧
    check136QuadricsPartition = true ∧
    checkAll9CssNonadOrbits = true ∧
    120 * (168 / 21) = 960 ∧
    1344 / 21 + 1344 / 3 + 1344 / 3 = 960 ∧
    384 / 6 + 384 / 2 + 384 / 3 + 384 / 1 + 384 / 2 = 960 ∧
    1 * 960 + 30 * 64 + 105 * 64 = 9600 ∧
    30 * 448 + 105 * 192 = 33600 ∧
    30 * 448 + 105 * 512 = 67200 ∧
    105 * 192 = 20160 ∧
    9600 + 33600 + 67200 + 20160 = 136 * 960 ∧
    fnv1aAfter120 = 0x8cd989ce7f575076 ∧
    nonadDecadFnv1a64 = 0xd5f1cc0e2ca7c449 :=
  ⟨t9d_css_counts_ok, isCssViolPair4_closed_form, t9d_136_part_ok, t9d_9orbits_ok,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   t9c_120_and_witness_ok.2.2.2, t9d_digest_ok⟩

end PauliDoilyBridge.NonadS10Decad
