module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.PauliAlgebra
public import PauliDoilyBridge.DoilyContextuality
public import PauliDoilyBridge.EightQubitSplits
public import PauliDoilyBridge.BridgeContracts
public import PauliDoilyBridge.SanigaGeometries

/-!
# Formal Challenge Statements (`Challenge.lean`)

Exports the 19 canonical statement abbreviations covering all four open bridge challenges
(`QCB-001` through `QCB-004`), the full 35-cut eight-qubit doily factorization theorem,
the quantum probability bridge, spectroscopy Cauchy–Schwarz, and Tsotchke Bell-test audit.
-/

namespace Challenge

open PauliDoilyBridge.PauliAlgebra
open PauliDoilyBridge.DoilyContextuality
open PauliDoilyBridge.EightQubitSplits
open PauliDoilyBridge.BridgeContracts
open PauliDoilyBridge.SanigaGeometries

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

public abbrev AllBridgeTheoremsStmt : Prop :=
  T1aStmt ∧ T1bStmt ∧ T1cStmt ∧ T1dStmt ∧ T1eStmt ∧ T1fStmt ∧
  T2aStmt ∧ T2bStmt ∧ T2cStmt ∧ T2dStmt ∧
  T3aStmt ∧ T3bStmt ∧ T3cStmt ∧ T3dStmt ∧ T3eStmt ∧
  T4aStmt ∧ T4bStmt ∧ T4cStmt ∧ T4dStmt ∧
  T5aStmt ∧ T5bStmt ∧ T5cStmt ∧ T5dStmt

end Challenge
