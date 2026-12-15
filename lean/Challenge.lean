module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.PauliAlgebra
public import PauliDoilyBridge.DoilyContextuality
public import PauliDoilyBridge.EightQubitSplits
public import PauliDoilyBridge.BridgeContracts
public import PauliDoilyBridge.SanigaGeometries
public import PauliDoilyBridge.UniversalDoilies
public import PauliDoilyBridge.UniversalRealSolids
public import PauliDoilyBridge.OvoidSplitsAG23
public import PauliDoilyBridge.NonadS10Decad
public import PauliDoilyBridge.QuasiQuadricExact

/-!
# Formal Challenge Statements (`Challenge.lean`)

Exports all 43 canonical statement abbreviations covering challenges `QCB-001` through `QCB-010`:
explicit matrix Pauli algebra, pure-kernel `GQ(2,2)` doily contextuality, 35-cut eight-qubit
doily factorization, quantum probability / spectroscopy / Bell audit bridge contracts, Metod
Saniga's three four-qubit geometric plates, universal all-`N` linear & quadratic doily rigidity,
linear parity lock & exhaustive 4-qubit `{10, 12}` lacunary gap, universal all-`n` real-solid
factorization, zero-cone theorem & spread-optimal measurement clique-cover bounds, the complete
classification of all `960` ovoids of `Q⁺(7,2)` under 2+2 splits & `AG(2,3)` embeddings, the
`S₁₀` Decad nonad geometry / `E'` / `E_M` / `css_sign` `1,365` barrier (`QCB-009`), and the
exact four-qubit quasi-quadric contextuality degrees `d(K_95)=55`, `d(K_103)=107`,
`d(S_B^(4))=123` (`+64` above spectral floor `59`), `d(S_B^+)=127` via carry-free base-`2^20`
`GF(2)` negative-parity-circuit packing duality and four-way parity digest (`QCB-010`).
-/

namespace Challenge

open PauliDoilyBridge.PauliAlgebra
open PauliDoilyBridge.DoilyContextuality
open PauliDoilyBridge.EightQubitSplits
open PauliDoilyBridge.BridgeContracts
open PauliDoilyBridge.SanigaGeometries
open PauliDoilyBridge.UniversalDoilies
open PauliDoilyBridge.UniversalRealSolids
open PauliDoilyBridge.OvoidSplitsAG23
open PauliDoilyBridge.NonadS10Decad
open PauliDoilyBridge.QuasiQuadricExactData
open PauliDoilyBridge.QuasiQuadricExact

public abbrev T1aStmt : Prop :=
  ∀ p q : Pauli1, p.mat * q.mat = Mat2.smul (GInt.iPow (Pauli1.phase p q)) (Pauli1.xor p q).mat

public abbrev T1bStmt : Prop :=
  ∀ p : Pauli1, p.mat * p.mat = Pauli1.I.mat

public abbrev T1cStmt : Prop :=
  ∀ p q : Pauli1, (p.mat * q.mat = q.mat * p.mat) ↔ Pauli1.clash p q = 0

public abbrev T1dStmt : Prop :=
  ∀ u v : PauliWord, commuteWord u v = commuteWord v u

public abbrev T1eStmt : Prop :=
  ∀ u v : PauliWord, commuteWord u v = true → phaseSum u v % 2 = 0

public abbrev T1fStmt : Prop :=
  ∀ u v : PauliWord, commuteWord u v = true → tripleNeg u v = tripleNeg v u

public abbrev T2aStmt : Prop :=
  checkGQ22 = true ∧
  doilyLines.length = 15 ∧
  (doilyLines.filter (fun L => L.neg)).length = 3 ∧
  doilyLines =
    [ ⟨1, 4, 5, false⟩, ⟨1, 8, 9, false⟩, ⟨1, 12, 13, false⟩,
      ⟨2, 4, 6, false⟩, ⟨2, 8, 10, false⟩, ⟨2, 12, 14, false⟩,
      ⟨3, 4, 7, false⟩, ⟨3, 8, 11, false⟩, ⟨3, 12, 15, false⟩,
      ⟨5, 10, 15, true⟩, ⟨5, 11, 14, false⟩, ⟨6, 9, 15, false⟩,
      ⟨6, 11, 13, true⟩, ⟨7, 9, 14, true⟩, ⟨7, 10, 13, false⟩ ]

public abbrev T2bStmt : Prop :=
  (∀ f : Nat → Bool, pmSquareMisses f ≥ 1) ∧ pmSquareMisses (fun _ => false) = 1

public abbrev T2cStmt : Prop :=
  ∀ f : Nat → Bool, doilyMisses f ≥ 3

public abbrev T2dStmt : Prop :=
  doilyMisses (fun _ => false) = 3 ∧ gaugeFixedOptCount = 40 ∧ 16 * gaugeFixedOptCount = 640

public abbrev T3aStmt : Prop :=
  let pts := (List.range 15).map (· + 1)
  let ws := pts.map solidWord
  (!ws.contains (idWord 8)) ∧
  ws.eraseDups.length = 15 ∧
  (pts.all fun a => pts.all fun b => commuteWord (solidWord a) (solidWord b)) = true ∧
  (ws.all fun w => yCount w % 2 == 0) = true

public abbrev T3bStmt : Prop :=
  all35Cuts.length = 35 ∧
  (all35Cuts.all fun (l, r) => pairingMatrix l == pairingMatrix r) = true

public abbrev T3cStmt : Prop :=
  (all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 0).length = 1 ∧
  (all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 2).length = 18 ∧
  (all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 4).length = 16 ∧
  gf2Rank4 (pairingMatrix [0, 1, 6, 7]) = 0 ∧
  gf2Rank4 (pairingMatrix [0, 1, 2, 5]) = 4 ∧
  gf2Rank4 (pairingMatrix [0, 5, 6, 7]) = 4

public abbrev T3dStmt : Prop :=
  (all35Cuts.all fun (l, _) =>
    let inside := (rank4Pairs.filter fun (i, j) => l.contains i && l.contains j).length
    (gf2Rank4 (pairingMatrix l) == 4) == (inside % 2 == 1)) = true

public abbrev T3eStmt : Prop :=
  let r4 := all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 4
  let halves := r4.flatMap fun (l, r) => [l, r]
  let negCnt (s : List Nat) := ((projectedLines s).filter fun L => L.neg).length
  r4.length = 16 ∧
  (rank4WitnessMasks.map fun (l, r, _, _) => (l, r)) = r4 ∧
  (halves.filter fun s => negCnt s == 3).length = 3 ∧
  (halves.filter fun s => negCnt s == 5).length = 16 ∧
  (halves.filter fun s => negCnt s == 7).length = 13 ∧
  (rank4WitnessMasks.all fun (l, r, kl, kr) => certifyCutPair l r kl kr) = true

public abbrev T4aStmt : Prop :=
  ∀ a b c neg : Bool,
    dimacsTripleSatisfied a b c neg = true ↔ xor (xor a b) c = neg

public abbrev T4bStmt : Prop :=
  ∀ (s : Int), (s = 1 ∨ s = -1) →
  ∀ (ma mb mc : Int),
    (∀ oa ob oc : Int, (oa = 1 ∨ oa = -1) → (ob = 1 ∨ ob = -1) → (oc = 1 ∨ oc = -1) →
      oa * ob * oc = -s →
      scaledJointProb ma mb mc (s * mc) (s * mb) (s * ma) s oa ob oc = 0) ∧
    (all8Outcomes.foldl
      (fun acc (o : Int × Int × Int) =>
        acc + scaledJointProb ma mb mc (s * mc) (s * mb) (s * ma) s o.1 o.2.1 o.2.2) 0 = 8)

public abbrev T4cStmt : Prop :=
  ∀ xs : List (Int × Int), (∀ p ∈ xs, 0 ≤ p.1) →
    sumWR xs * sumWR xs ≤ sumW xs * sumWR2 xs

public abbrev T4dStmt : Prop :=
  (∀ p q : Int, q > 0 → 2 * (p - q) * (p - q) = q * q → p < 2 * q) ∧
  (∀ e1 e2 e3 e4 : Int, -1 ≤ e1 → e1 ≤ 1 → -1 ≤ e2 → e2 ≤ 1 →
    -1 ≤ e3 → e3 ≤ 1 → -1 ≤ e4 → e4 ≤ 1 →
    (1 - e1 * e1) + (1 - e2 * e2) + (1 - e3 * e3) + (1 - e4 * e4) ≤ 4)

public abbrev T5aStmt : Prop :=
  let r4 := all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 4
  let pts := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  (r4.all fun (l, r) =>
    pts.all fun m =>
      (yCount (projectedWord l m) % 2 == 0) == (yCount (projectedWord r m) % 2 == 0)) = true ∧
  (r4.filter fun (l, _) => projectedRealCount l == 9 && projectedRealLineCount l == 6).length = 12 ∧
  (r4.filter fun (l, _) => projectedRealCount l == 5 && projectedRealLineCount l == 0).length = 4 ∧
  projectedRealCount [0, 1, 2, 5] = 9 ∧ projectedRealLineCount [0, 1, 2, 5] = 6 ∧
  projectedRealCount [0, 5, 6, 7] = 5 ∧ projectedRealLineCount [0, 5, 6, 7] = 0 ∧
  projectedRealCount [0, 1, 2, 4] = 5 ∧ projectedRealLineCount [0, 1, 2, 4] = 0

public abbrev T5bStmt : Prop :=
  let hs := sanigaHeptad4Codes
  (hs.all fun h => !isReal4 h) = true ∧
  ((List.range 7).all fun i => (List.range 7).all fun j =>
    if i == j then true else !comm4 (hs.getD i 0) (hs.getD j 0)) = true ∧
  hs.foldl Nat.xor 0 = 0 ∧
  count255 inLinearTroily4 = 63 ∧
  count63 (fun m => inLinearTroily4 (linearTroilyAt m)) = 63 ∧
  linearTroilyTripleCodes.length = 35 ∧
  (linearTroilyTripleCodes.all fun u => inLinearTroily4 u && isReal4 u) = true ∧
  count255 (fun u => inLinearTroily4 u && isReal4 u) = 35 ∧
  Nat.xor (Nat.xor (hs.getD 6 0) (hs.getD 0 0)) (hs.getD 1 0) = encode4 [.I, .I, .X, .I] ∧
  Nat.xor (Nat.xor (hs.getD 3 0) (hs.getD 5 0)) (hs.getD 6 0) = encode4 [.Y, .Z, .I, .Y] ∧
  Nat.xor (Nat.xor (hs.getD 1 0) (hs.getD 2 0)) (hs.getD 4 0) = encode4 [.I, .I, .I, .Z] ∧
  Nat.xor (Nat.xor (hs.getD 0 0) (hs.getD 3 0)) (hs.getD 4 0) = encode4 [.X, .X, .I, .I] ∧
  Nat.xor (Nat.xor (hs.getD 0 0) (hs.getD 2 0)) (hs.getD 5 0) = encode4 [.X, .X, .X, .I] ∧
  linearTroilyLineStats false = (315, 118) ∧
  linearTroilyLineStats true = (105, 37) ∧
  collect255 (fun u => hs.all fun h => comm4 u h) =
    [encode4 [.I, .X, .X, .Z], encode4 [.Z, .Y, .X, .I], encode4 [.Z, .Z, .I, .Z]]

public abbrev T5cStmt : Prop :=
  ppigZ15Codes.length = 15 ∧
  ppigX15Codes.length = 15 ∧
  ppigCommutingOffsets = [0, 2, 3, 6, 8, 13, 14] ∧
  count255 isReal4 = 135 ∧
  all256 (fun u => ppigHitCount u == (if u != 0 && isReal4 u then 1 else 0)) = true

public abbrev T5dStmt : Prop :=
  (octadPoleCodes.all fun p => !isReal4 p) = true ∧
  ((List.range 8).all fun i => (List.range 8).all fun j =>
    if i == j then true else !comm4 (octadPoleCodes.getD i 0) (octadPoleCodes.getD j 0)) = true ∧
  octadPoleCodes.foldl Nat.xor 0 = octadCenterCode ∧
  isReal4 octadCenterCode = true ∧
  (octadPoleCodes.all fun p =>
    count255 (fun u => isReal4 u && comm4 p u) == 63 && !comm4 p octadCenterCode) = true ∧
  count255 (fun u => isReal4 u && comm4 octadCenterCode u) = 71 ∧
  octadMultiplicityStats = (1575, 35, 840, 420, 280)

public abbrev T6aStmt : Prop :=
  ∀ ν : Nat → Bool, all10GridsOdd ν = true →
    let s := pointSwitchOfSign ν
    (∀ i < 15, ν i = xor (stdSign i) (coboundary s i)) ∧
    (∀ f : Nat → Bool, missesOfSign ν f = doilyMisses (fun m => xor (f m) (s m))) ∧
    (∀ f : Nat → Bool, missesOfSign ν f ≥ 3) ∧
    missesOfSign ν s = 3 ∧
    3 ≤ negCountOfSign ν ∧
    negCountOfSign ν ≤ 12 ∧
    (∀ f : Nat → Bool, (fun m => xor (xor (f m) (s m)) (s m)) = f) ∧
    16 * gaugeFixedOptCount = 640

public abbrev T6bStmt : Prop :=
  ∀ g0 g1 g2 g3 : PauliWord, SympBasis g0 g1 g2 g3 →
    let ν := linearDoilySign g0 g1 g2 g3
    all10GridsOdd ν = true ∧
    (∀ f : Nat → Bool, missesOfSign ν f ≥ 3) ∧
    (missesOfSign ν (pointSwitchOfSign ν) = 3) ∧
    negCountOfSign ν % 2 = 1 ∧
    3 ≤ negCountOfSign ν ∧
    negCountOfSign ν ≤ 12

public abbrev T6cStmt : Prop :=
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
    negCountOfSign (quadDoilySign w5_g0 w5_g1 w5_g2 w5_g3 w5_pole 12) = 12)

public abbrev T6dStmt : Prop :=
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
  census4QQuadratic.foldl (· + ·) 0 = 1370880

public abbrev T7aStmt : Prop :=
  ∀ (mask : List Bool) (u v : PauliWord),
    mask.length = u.length → mask.length = v.length →
    commuteWord u v = true →
    yCount u % 2 = 0 →
    let uL := projLeft mask u;  let vL := projLeft mask v
    let uR := projRight mask u; let vR := projRight mask v
    commuteWord uL vL = commuteWord uR vR ∧
    (yCount uL % 2 == 0) = (yCount uR % 2 == 0) ∧
    (commuteWord uL vL = true → xor (tripleNeg uL vL) (tripleNeg uR vR) = tripleNeg u v)

public abbrev T7bStmt : Prop :=
  ∀ (mask : List Bool) (g0 g1 g2 g3 : PauliWord),
    mask.length = g0.length →
    RealSolidBasis g0 g1 g2 g3 →
    let l0 := projLeft mask g0;  let l1 := projLeft mask g1
    let l2 := projLeft mask g2;  let l3 := projLeft mask g3
    let r0 := projRight mask g0; let r1 := projRight mask g1
    let r2 := projRight mask g2; let r3 := projRight mask g3
    SympBasis l0 l1 l2 l3 →
      SympBasis r0 r1 r2 r3 ∧
      (∀ f : Nat → Bool, missesOfSign (linearDoilySign l0 l1 l2 l3) f ≥ 3) ∧
      (∀ f : Nat → Bool, missesOfSign (linearDoilySign r0 r1 r2 r3) f ≥ 3) ∧
      negCountOfSign (linearDoilySign l0 l1 l2 l3) % 2 = 1 ∧
      negCountOfSign (linearDoilySign r0 r1 r2 r3) % 2 = 1 ∧
      realPointCountOfBasis l0 l1 l2 l3 = realPointCountOfBasis r0 r1 r2 r3 ∧
      realLineCountOfBasis l0 l1 l2 l3 = realLineCountOfBasis r0 r1 r2 r3 ∧
      ((realPointCountOfBasis l0 l1 l2 l3 = 9 ∧ realLineCountOfBasis l0 l1 l2 l3 = 6) ∨
       (realPointCountOfBasis l0 l1 l2 l3 = 5 ∧ realLineCountOfBasis l0 l1 l2 l3 = 0))

public abbrev T7cStmt : Prop :=
  w32SpreadLines.length = 5 ∧
  checkW32Spread = true ∧
  plate2W52SpreadPlanes.length = 9 ∧
  checkSpreadCover4 inLinearTroily4
    (plate2W52SpreadPlanes.map fun (a, b, c) => planePoints7 a b c) 7 = true ∧
  plate1Q7pSpreadSolids.length = 9 ∧
  checkSpreadCover4 isReal4
    (plate1Q7pSpreadSolids.map fun (a, b, c, d) => solidPoints15 a b c d) 15 = true

public abbrev T8aStmt : Prop :=
  allGridPoles2.length = 10 ∧
  (allGridPoles2.filter fun a => negLineCount2 (hypGrid2 a) == 1).length = 9 ∧
  (allGridPoles2.filter fun a => negLineCount2 (hypGrid2 a) == 3).length = 1 ∧
  negLineCount2 (hypGrid2 15) = 3 ∧
  (allGridPoles2.all fun a =>
    if a == 0 then (hypGrid2 a).length == 9 && (hypGrid2 a).all isReal2
    else let ev := (hypGrid2 a).filter isReal2; ev.length == 5 && commPairCount2 ev == 6) = true ∧
  all72GridOvoids12_34.length = 72 ∧
  allDistinctLists (all72GridOvoids12_34.map sortNat) = true ∧
  (all72GridOvoids12_34.all fun ov => isValidOvoid4 ov && isAG23Split ov 0) = true ∧
  (all72GridOvoids12_34.all fun ov => (doubleNegPoints ov 0).length == 1) = true ∧
  (all72GridOvoids12_34.filter fun ov => doubleNegPoints ov 0 == [255]).length = 8 ∧
  (all72GridOvoids12_34.filter fun ov =>
    match doubleNegPoints ov 0 with
    | [w] => weight4Code w == 4 && yCount4Code w == 2
    | _ => false).length = 32 ∧
  (all72GridOvoids12_34.filter fun ov =>
    match doubleNegPoints ov 0 with
    | [w] => weight4Code w == 4 && yCount4Code w == 0
    | _ => false).length = 32

public abbrev T8bStmt : Prop :=
  checkO8pTransitivity = true ∧
  countAntiCliques 6 antiA3 = 2 ∧
  135 * 64 * 28 * 2 = 960 * (9 * 8 * 7) ∧
  b4OrbitReps.length = 13 ∧
  strictLexSorted b4OrbitReps = true ∧
  (b4OrbitReps.all fun ov => isValidOvoid4 ov && isStrictAsc ov) = true ∧
  allDistinctLists ((b4OrbitReps.zip orbitStabs13).map fun (ov, st) => orbitInvariantSig ov st) = true ∧
  orbitSizes13 = [24, 8, 48, 192, 96, 48, 64, 96, 24, 96, 64, 192, 8] ∧
  orbitSizes13.foldl (· + ·) 0 = 960 ∧
  (b4OrbitReps.all fun ov =>
    [0, 1, 2].all fun s =>
      let k := splitIdCount ov s
      (k == 0) == isAG23Split ov s &&
      (k != 3 || isT3EllipticComplementSplit ov s)) = true ∧
  [countOvoidsWithGridSplits orbitSizes13 0, countOvoidsWithGridSplits orbitSizes13 1,
   countOvoidsWithGridSplits orbitSizes13 2, countOvoidsWithGridSplits orbitSizes13 3] = [760, 192, 0, 8] ∧
  [countSplitsWithK orbitSizes13 0, countSplitsWithK orbitSizes13 1,
   countSplitsWithK orbitSizes13 2, countSplitsWithK orbitSizes13 3] = [216, 1944, 648, 72] ∧
  [countOvoidsWithProfile orbitSizes13 [0,0,0], countOvoidsWithProfile orbitSizes13 [0,1,1],
   countOvoidsWithProfile orbitSizes13 [1,1,1], countOvoidsWithProfile orbitSizes13 [1,1,2],
   countOvoidsWithProfile orbitSizes13 [1,2,2], countOvoidsWithProfile orbitSizes13 [2,2,2],
   countOvoidsWithProfile orbitSizes13 [1,2,3], countOvoidsWithProfile orbitSizes13 [2,2,3]] =
    [8, 192, 272, 288, 120, 8, 48, 24]

public abbrev T8cStmt : Prop :=
  all8TripleGridOvoids.length = 8 ∧
  strictLexSorted all8TripleGridOvoids = true ∧
  all8TripleGridOvoids.getD 4 [] = metodPdfOvoid ∧
  (all8TripleGridOvoids.all fun ov =>
    isValidOvoid4 ov &&
    ov.foldl Nat.xor 0 == 0 &&
    (ov.filter fun u => weight4Code u == 3 && yCount4Code u == 0).length == 8 &&
    ov.contains 255 &&
    isAG23Split ov 0 && isAG23Split ov 1 && isAG23Split ov 2 &&
    doubleNegPoints ov 0 == [255] &&
    doubleNegPoints ov 1 == [255] &&
    doubleNegPoints ov 2 == [255] &&
    checkTripleAG23Pencil ov) = true ∧
  all33Weight3PlusYYYY = all33CodesLiteral ∧
  checkTwoComplementarySpreads = true

public abbrev T8dStmt : Prop :=
  checkMetodThreePlates36Lines = true ∧
  (∀ (c : Fin 9 → Int) (s : Fin 9 → Fin 9 → Int),
    (∀ i j : Fin 9, s j i = - s i j) →
    offDiagCl9 c s = 0) ∧
  cl9SquareDiag (fun _ => 1) = 9 ∧
  witnessProductSquare8 < cl9SquareDiag (fun _ => 1)

public abbrev T9aStmt : Prop :=
  checkDecadBijectionAndAtoms = true ∧
  (∀ m1 m2 : Nat, m1 < 1024 → m2 < 1024 → pop10F m1 % 2 = 0 → pop10F m2 % 2 = 0 →
    comm4 (decadMaskCode m1) (decadMaskCode m2) = ((pop10F (m1 &&& m2)) % 2 == 0)) ∧
  nonadLineCountsS10 = (1575, 3150, 630) ∧
  checkTenHyperbolicsInNonad = true ∧
  checkCanonicalEPrimeLinePartition = true ∧
  check24UniformCombinatorial = true ∧
  (∀ V M : Nat, 24 * V ≥ 120 * M → V ≥ 5 * M)

public abbrev T9bStmt : Prop :=
  check420Grids8Uniform = true ∧
  checkIntact10Coverage = true ∧
  (∀ f : Nat → Bool, violE12 f ≥ 53) ∧
  (∀ f : Nat → Bool, sumIntact10 f + 2 * violE12 f = 4 * violEPrime012 f) ∧
  (∀ f : Nat → Bool, violEPrime012 f ≤ 251 → ∃ p ∈ intact10Poles, violSection p f ≤ 89)

public abbrev T9cStmt : Prop :=
  checkEmLiteralsAndCornerXor = true ∧
  em4096Histogram = [(27, 630), (29, 1260), (31, 630), (33, 630), (35, 630),
                     (39, 105), (41, 126), (43, 63), (51, 21), (63, 1)] ∧
  (∀ f : Nat → Bool, 27 ≤ violEM012 f ∧ violEM012 f ≤ 99) ∧
  violS10Triple nineQuadricsOptFn = (238, 476, 882) ∧
  sumViol nineQuadricsOptFn (ellipticNonadLines 0 3 4) = 252 ∧
  nineQElliptic120Hist = [(252, 1), (267, 14), (270, 42), (273, 42), (276, 21)]

public abbrev T9dStmt : Prop :=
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
  nonadDecadFnv1a64 = 0xd5f1cc0e2ca7c449

public abbrev T10aStmt : Prop :=
  (∀ (mask capD expectedSumW d : Nat) (lc : List (List Nat)) (cc : List (List (Nat × List Nat))),
    checkPackingCert mask capD expectedSumW lc cc = true →
    capD * (d - 1) < expectedSumW →
    ∀ f : Nat → Bool, d ≤ cfgViolCount mask f) ∧
  cfgPointCount k95Mask = 95 ∧
  (cfgLines k95Mask).length = 635 ∧
  (∀ f : Nat → Bool, 55 ≤ cfgViolCount k95Mask f) ∧
  cfgViolCount k95Mask (bitAt k95WitMask) = 55

public abbrev T10bStmt : Prop :=
  cfgPointCount k103Mask = 103 ∧
  (cfgLines k103Mask).length = 759 ∧
  (∀ f : Nat → Bool, 107 ≤ cfgViolCount k103Mask f) ∧
  cfgViolCount k103Mask (bitAt k103WitMask) = 107

public abbrev T10cStmt : Prop :=
  cfgPointCount sb4FlipMask = 135 ∧
  (cfgLines sb4FlipMask).length = 1063 ∧
  123 - 59 = 64 ∧
  (∀ f : Nat → Bool, 123 ≤ cfgViolCount sb4FlipMask f) ∧
  cfgViolCount sb4FlipMask (bitAt sb4FlipWitMask) = 123

public abbrev T10dStmt : Prop :=
  cfgPointCount sbAugMask = 143 ∧
  (cfgLines sbAugMask).length = 1219 ∧
  (∀ f : Nat → Bool, 127 ≤ cfgViolCount sbAugMask f) ∧
  cfgViolCount sbAugMask (bitAt sbAugWitMask) = 127 ∧
  qqExactFnv1a64 = qqExactExpectedDigest

public abbrev AllBridgeTheoremsStmt : Prop :=
  T1aStmt ∧ T1bStmt ∧ T1cStmt ∧ T1dStmt ∧ T1eStmt ∧ T1fStmt ∧
  T2aStmt ∧ T2bStmt ∧ T2cStmt ∧ T2dStmt ∧
  T3aStmt ∧ T3bStmt ∧ T3cStmt ∧ T3dStmt ∧ T3eStmt ∧
  T4aStmt ∧ T4bStmt ∧ T4cStmt ∧ T4dStmt ∧
  T5aStmt ∧ T5bStmt ∧ T5cStmt ∧ T5dStmt ∧
  T6aStmt ∧ T6bStmt ∧ T6cStmt ∧ T6dStmt ∧
  T7aStmt ∧ T7bStmt ∧ T7cStmt ∧
  T8aStmt ∧ T8bStmt ∧ T8cStmt ∧ T8dStmt ∧
  T9aStmt ∧ T9bStmt ∧ T9cStmt ∧ T9dStmt ∧
  T10aStmt ∧ T10bStmt ∧ T10cStmt ∧ T10dStmt

end Challenge
