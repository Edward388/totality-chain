/-
  lib/acc/AccTopMajC.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (c) top_maj of window 5): the top
  majority for a layered circuit. The layers (top first) carry (gates, k, n, t): prime k + 1 and seed tuples TupB
  (k+1) n t. For a seed list σ the layers with their seeds are layT Gl σ, folded by AccDepthBd.foldB into P σ and the
  reading function hOf (moduli σ). A seed list is bad at x when some gate's bad-seed indicator at the exact layer
  values is nonzero; a seed list bad in no layer makes every layer good (good_of_bad). Then, if fewer than half of
  the seed lists are bad (AccGoodMajor), evLC n C x = majZ #Seeds (Σ_σ [xb (h_σ (P_σ (emb x))) flag]).
    GL, layT, valsG, gbadL, lbs, StatOK      layers with parameters, seeds attached, layer bad indicators
    valsT_layT, gatesOf_layT, good_of_bad
    top_maj                                  evLC n C x = majZ (totP Ls) (Σ_σ [ … ])
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTopMajS
import lib.acc.AccDepthBd

namespace LibAccTopMajC
open LibMod LibZp LibAccMultilin LibAccRSCount LibAccRSRounds LibAccUnion LibAccGoodSeed LibAccSeedMatch
  LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccLayerC LibAccWirePol LibAccGatePolL LibAccEvalI LibAccGateI
  LibAccGateDeg LibAccDepthSeed LibAccDepthBd

/-- layers, top first: gates, k (prime k + 1), n and t of the seed tuples. -/
abbrev GL := List (List LG × Nat × Nat × Nat)

def layT : GL → List (List (List Nat)) → List Lay
  | [], _ => []
  | (gs, k, _, _) :: Gl, σ => (gs, k, hdS σ) :: layT Gl (tlS σ)

def valsG (v : List Bool) : GL → List Bool
  | [] => v
  | (gs, _, _, _) :: Gl => evLayer (valsG v Gl) gs

def gatesG : GL → List (List LG)
  | [] => []
  | (gs, _, _, _) :: Gl => gs :: gatesG Gl

/-- bad-seed indicators of the gates of a layer at the values below. -/
def gbadL (k : Nat) (vals : List Bool) : List LG → List (List (List Nat) → Nat)
  | [] => []
  | g :: gs => gateBad k g vals :: gbadL k vals gs

/-- seed spaces and layer bad indicators at the bottom values v. -/
def lbs (v : List Bool) : GL → List LB
  | [] => []
  | (gs, k, n, t) :: Gl => ((k + 1, n, t), anyI (gbadL k (valsG v Gl) gs)) :: lbs v Gl

/-- static conditions of every layer: k ≥ 1, k + 1 prime, every modK gate uses k + 1. -/
def StatOK : GL → Prop
  | [] => True
  | (gs, k, _, _) :: Gl => (1 ≤ k ∧ Prime1 k ∧ ∀ i g, nthL gs i = some g → ∀ p e, g.1 = GK.modK p e → p = k + 1) ∧
      StatOK Gl

theorem valsT_layT (v : List Bool) : ∀ (Gl : GL) (σ : List (List (List Nat))), valsT v (layT Gl σ) = valsG v Gl
  | [], _ => rfl
  | (gs, _, _, _) :: Gl, σ => by
    show evLayer (valsT v (layT Gl (tlS σ))) gs = evLayer (valsG v Gl) gs
    rw [valsT_layT v Gl (tlS σ)]

theorem gatesOf_layT : ∀ (Gl : GL) (σ : List (List (List Nat))), gatesOf (layT Gl σ) = gatesG Gl
  | [], _ => rfl
  | (gs, _, _, _) :: Gl, σ => by
    show gs :: gatesOf (layT Gl (tlS σ)) = gs :: gatesG Gl
    rw [gatesOf_layT Gl (tlS σ)]

theorem gbad_zero (k : Nat) (vals : List Bool) (s : List (List Nat)) :
    ∀ (gs : List LG), anyI (gbadL k vals gs) s = 0 → ∀ i g, nthL gs i = some g → gateBad k g vals s = 0
  | [], _, _, _, h => nomatch h
  | g' :: gs, h, i, g, hi => by
    match anyI_zero _ _ s h with
    | ⟨h1, h2⟩ =>
      match i with
      | 0 =>
        have e : g' = g := Option.some.inj hi
        rw [← e]; exact h1
      | i + 1 => exact gbad_zero k vals s gs h2 i g hi

theorem orN_zero {a c : Nat} (h : orN a c = 0) : a = 0 ∧ c = 0 := by
  cases a with
  | zero => exact ⟨rfl, h⟩
  | succ _ => exact nomatch h

/-- **A seed list bad in no layer makes every layer good.** -/
theorem good_of_bad (v : List Bool) : ∀ (Gl : GL) (σ : List (List (List Nat))), StatOK Gl →
    badS (lbs v Gl) σ = 0 → GoodT v (layT Gl σ)
  | [], _, _, _ => trivial
  | (gs, k, n, t) :: Gl, σ, ⟨⟨hk, hp, hm⟩, hS⟩, h => by
    match orN_zero h with
    | ⟨h1, h2⟩ =>
      refine ⟨⟨hk, hp, fun i g hi => ⟨hm i g hi, ?_⟩⟩, good_of_bad v Gl (tlS σ) hS h2⟩
      rw [valsT_layT]
      exact gbad_zero k (valsG v Gl) (hdS σ) gs h1 i g hi

/-- the 0/1 output of seed list σ at x. -/
def outS (n : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat × Bool) (x : Nat → Bool) (σ : List (List (List Nat))) : Bool :=
  xb (hOf (foldB (layT Gl σ) Bd 1 1 (varI w.1)).2 (evalI (foldB (layT Gl σ) Bd 1 1 (varI w.1)).1 (emb n x))) w.2

/-- **S2 (c) top_maj:** if every enumerated seed list satisfies the bounds and fewer than half of the seed lists are
    bad at x, the circuit value is the majority of the seed outputs. -/
theorem top_maj (n : Nat) (C : LCo) (Gl : GL) (Bd : List (Nat × Nat)) (hC : C.1 = revL (gatesG Gl)) (hS : StatOK Gl)
    (x : Nat → Bool) (hB : ∀ σ, InP (lbs (varL n x) Gl) σ → BdOK (layT Gl σ) Bd)
    (hbad : 2 * cntP (lbs (varL n x) Gl) (badS (lbs (varL n x) Gl)) < totP (lbs (varL n x) Gl)) :
    evLC n C x = majZ (totP (lbs (varL n x) Gl))
      (Int.ofNat (cntP (lbs (varL n x) Gl) (fun σ => bv (outS n Gl Bd C.2 x σ)))) := by
  refine (top_maj_gen (lbs (varL n x) Gl) (outS n Gl Bd C.2 x) (evLC n C x) hbad (fun σ hσ h0 => ?_)).symm
  have hG := good_of_bad (varL n x) Gl σ hS h0
  have hv := foldB_value (varL n x) (layT Gl σ) Bd 1 1 (varI C.2.1) hG (hB σ hσ) (degLe_varI C.2.1) (norm_varI1 C.2.1)
  rw [evalI_varI] at hv
  unfold outS hOf emb
  rw [← hv]
  show xb (readB (Int.ofNat (bv (nthB (valsT (varL n x) (layT Gl σ)) C.2.1)))) C.2.2 = xb (nthB (evLayers (varL n x) C.1) C.2.1) C.2.2
  rw [readB_vB, hC, ← gatesOf_layT Gl σ, evLayers_revL]

end LibAccTopMajC

#print axioms LibAccTopMajC.valsT_layT
#print axioms LibAccTopMajC.gatesOf_layT
#print axioms LibAccTopMajC.gbad_zero
#print axioms LibAccTopMajC.orN_zero
#print axioms LibAccTopMajC.good_of_bad
#print axioms LibAccTopMajC.top_maj
