/-
  lib/acc/AccSatCostB12.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  twelfth piece of the counted build (AccSatCostB): the fold foldB2 of AccFold2 (the polynomial part of satF's build) is
  the generic fold of AccSatCostB11 on the layer list layersOf: layer (gs, k, s) with bound data Bd, D, N becomes
  (depth2 N, |gs|, gQ k gs s), with Bd, D, N updated as in foldB2.
    layersOf, fold_bridge    (foldB2 T Bd D N r).1 = foldV (layersOf T Bd D N) r
    foldB2_cost              the counted fold of layersOf has count ≤ FC a W (layersOf …) t D' when every gate
                             polynomial has at most a terms of width ≤ W
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB11

namespace LibAccSatCostB12
open LibMod LibInt LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI
  LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg
  LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccDepthSeed LibAccDepthBd LibAccFoldI LibAccDepth2 LibAccSatCostB7 LibAccSatCostB11

/-- the layers of foldB2 as generic layers. -/
def layersOf : List Lay → List (Nat × Nat) → Nat → Nat → List Layer
  | [], _, _, _ => []
  | (gs, k, s) :: T, Bd, D, N =>
    (depth2 N, gs.length, gQ k gs s) ::
      layersOf T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

theorem fold_bridge : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI),
    (LibAccFold2.foldB2 T Bd D N r).1 = foldV (layersOf T Bd D N) r
  | [], _, _, _, _ => rfl
  | (gs, k, s) :: T, Bd, D, N, r =>
    fold_bridge T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
      (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r)

/-- every gate polynomial of every layer has at most a terms of width ≤ W. -/
def GOK (a W : Nat) : List Lay → Prop
  | [] => True
  | (gs, k, s) :: T => (∀ i, nT (gQ k gs s i) ≤ a ∧ WdLe W (gQ k gs s i)) ∧ GOK a W T

theorem gok_layers (a W : Nat) : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat), GOK a W T →
    GatesOK a W (layersOf T Bd D N)
  | [], _, _, _, _ => trivial
  | (_, _, _) :: T, _, _, _, ⟨h1, h2⟩ => ⟨h1, gok_layers a W T _ _ _ h2⟩

/-- **The counted polynomial fold of satF's build.** -/
theorem foldB2_cost (a W : Nat) (ha : 1 ≤ a) (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (hg : GOK a W T)
    (r : PolI) (t D' : Nat) (hn : nT r ≤ t) (hw : WdLe D' r) :
    (foldC (layersOf T Bd D N) r).1 = (LibAccFold2.foldB2 T Bd D N r).1 ∧
      (foldC (layersOf T Bd D N) r).2 ≤ FC a W (layersOf T Bd D N) t D' :=
  ⟨(fold_val _ r).trans (fold_bridge T Bd D N r).symm,
   (fold_le a W ha _ (gok_layers a W T Bd D N hg) r t D' hn hw).1⟩

end LibAccSatCostB12

#print axioms LibAccSatCostB12.fold_bridge
#print axioms LibAccSatCostB12.gok_layers
#print axioms LibAccSatCostB12.foldB2_cost
