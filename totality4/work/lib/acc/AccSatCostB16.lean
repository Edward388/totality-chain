/-
  lib/acc/AccSatCostB16.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  sixteenth piece of the counted build (AccSatCostB): the folded seed polynomials polsS of AccSumSym, counted. One fold
  per seed list σ; the cost bound of a fold does not depend on σ (only the gate polynomials do), so it is computed on
  a σ-free shape.
    polsC, pols_val          counted polsS (value equals polsS)
    shL, fc_shape, ft_shape  the cost and term bounds FC, FT of a fold depend only on the shape
    AllS, pols_le            if every seed list satisfies GOK a W, the cost is ≤ |ss|·FC and every folded polynomial
                             has ≤ FT terms
    sumP_nT, sumP_le         terms of the sum ≤ |ss|·FT
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB15
import lib.acc.AccSumSym

namespace LibAccSatCostB16
open LibAccGateI LibAccSubstI LibAccSatCostB7 LibAccSatCostB8 LibAccSatCostB9 LibAccSatCostB11 LibAccSatCostB12
  LibAccSatCostB13 LibAccLayerC LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccTopMajC LibAccMajSum LibAccFold2 LibAccGoodMajor LibAccDNBound LibAccFoldI

abbrev Sig := List (List (List Nat))

/-- **counted polsS.** -/
def polsC (Gl : GL) (Bd : List (Nat × Nat)) (w N : Nat) : List Sig → List PolI × Nat
  | [] => ([], 0)
  | σ :: ss => ((foldC (layersOf (layT Gl σ) Bd 1 N) (varI w)).1 :: (polsC Gl Bd w N ss).1,
      (foldC (layersOf (layT Gl σ) Bd 1 N) (varI w)).2 + (polsC Gl Bd w N ss).2)

theorem pols_val (Gl : GL) (Bd : List (Nat × Nat)) (w N : Nat) : ∀ ss : List Sig,
    (polsC Gl Bd w N ss).1 = LibAccFqRounds.mapL (fun σ => (foldB2 (layT Gl σ) Bd 1 N (varI w)).1) ss
  | [] => rfl
  | σ :: ss => by
    show (foldC (layersOf (layT Gl σ) Bd 1 N) (varI w)).1 :: (polsC Gl Bd w N ss).1 = _ :: _
    rw [pols_val Gl Bd w N ss, fold_val, ← fold_bridge]

theorem polsS_eq (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (ss : List Sig) :
    LibAccSumSym.polsS Gl Bd w ss = (polsC Gl Bd w (LibAccTopOne.lenS ss) ss).1 :=
  (pols_val Gl Bd w _ ss).symm

/-- the σ-free shape of a fold. -/
def shL : GL → List (Nat × Nat) → Nat → Nat → List Layer
  | [], _, _, _ => []
  | (gs, _, _, _) :: Gl, Bd, D, N =>
    (depth2 N, gs.length, fun _ => []) :: shL Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

theorem fc_shape (a W : Nat) : ∀ (Gl : GL) (σ : Sig) (Bd : List (Nat × Nat)) (D N t D' : Nat),
    FC a W (layersOf (layT Gl σ) Bd D N) t D' = FC a W (shL Gl Bd D N) t D'
  | [], _, _, _, _, _, _ => rfl
  | (gs, k, _, _) :: Gl, σ, Bd, D, N, t, D' => by
    show _ + _ + FC a W (layersOf (layT Gl (tlS σ)) _ _ _) _ _ = _ + _ + FC a W (shL Gl _ _ _) _ _
    rw [fc_shape a W Gl (tlS σ)]

theorem ft_shape (a W : Nat) : ∀ (Gl : GL) (σ : Sig) (Bd : List (Nat × Nat)) (D N t D' : Nat),
    FT a W (layersOf (layT Gl σ) Bd D N) t D' = FT a W (shL Gl Bd D N) t D'
  | [], _, _, _, _, _, _ => rfl
  | (gs, k, _, _) :: Gl, σ, Bd, D, N, t, D' => by
    show FT a W (layersOf (layT Gl (tlS σ)) _ _ _) _ _ = FT a W (shL Gl _ _ _) _ _
    exact ft_shape a W Gl (tlS σ) _ _ _ _ _

def AllS (P : Sig → Prop) : List Sig → Prop
  | [] => True
  | σ :: ss => P σ ∧ AllS P ss

def AllP (P : PolI → Prop) : List PolI → Prop
  | [] => True
  | p :: ps => P p ∧ AllP P ps

theorem len_pols (Gl : GL) (Bd : List (Nat × Nat)) (w N : Nat) : ∀ ss : List Sig,
    LibAccTopOne.lenS (polsC Gl Bd w N ss).1 = LibAccTopOne.lenS ss
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (len_pols Gl Bd w N ss)

/-- **Cost of the folded seed polynomials.** -/
theorem pols_le (a W : Nat) (ha : 1 ≤ a) (Gl : GL) (Bd : List (Nat × Nat)) (w N : Nat) : ∀ ss : List Sig,
    AllS (fun σ => GOK a W (layT Gl σ)) ss →
    (polsC Gl Bd w N ss).2 ≤ LibAccTopOne.lenS ss * FC a W (shL Gl Bd 1 N) 1 1 ∧
      AllP (fun p => nT p ≤ FT a W (shL Gl Bd 1 N) 1 1) (polsC Gl Bd w N ss).1
  | [], _ => ⟨Nat.zero_le _, trivial⟩
  | σ :: ss, ⟨hg, hs⟩ => by
    have hf := fold_le a W ha _ (gok_layers a W _ Bd 1 N hg) (varI w) 1 1 (Nat.le_refl 1) (wd_varI 1 w (Nat.le_refl 1))
    rw [fc_shape, ft_shape] at hf
    have ih := pols_le a W ha Gl Bd w N ss hs
    refine ⟨?_, ⟨?_, ih.2⟩⟩
    · show _ + _ ≤ (LibAccTopOne.lenS ss + 1) * _
      rw [Nat.succ_mul, Nat.add_comm (LibAccTopOne.lenS ss * _)]
      exact Nat.add_le_add hf.1 ih.1
    · show nT (foldC _ _).1 ≤ _
      rw [fold_val]; exact hf.2.1

/-- **Terms of the sum.** -/
theorem sumP_le (b : Nat) : ∀ Ps : List PolI, AllP (fun p => nT p ≤ b) Ps → nT (sumP Ps) ≤ LibAccTopOne.lenS Ps * b
  | [], _ => Nat.zero_le _
  | P :: Ps, ⟨h, hs⟩ => by
    show nT (P ++ sumP Ps) ≤ (LibAccTopOne.lenS Ps + 1) * b
    rw [nT_app, Nat.succ_mul, Nat.add_comm (LibAccTopOne.lenS Ps * b)]
    exact Nat.add_le_add h (sumP_le b Ps hs)

end LibAccSatCostB16

#print axioms LibAccSatCostB16.pols_val
#print axioms LibAccSatCostB16.polsS_eq
#print axioms LibAccSatCostB16.fc_shape
#print axioms LibAccSatCostB16.ft_shape
#print axioms LibAccSatCostB16.len_pols
#print axioms LibAccSatCostB16.pols_le
#print axioms LibAccSatCostB16.sumP_le
