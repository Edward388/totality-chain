/-
  lib/acc/AccSatCostB18.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  eighteenth piece of the counted build (AccSatCostB): the SYM AND list symS of AccSumSym, counted in full (folds of all
  seed lists, the sum, the SYM list), with a bound that does not depend on the seed lists.
    dn_shape              the degree/norm bound DNfun2 of a fold depends only on the shape
    normLe_pols           every folded seed polynomial has norm ≤ Nb := (DNfun2 (layT Gl []) Bd 1 N).2
    norm_sum_le           norm (sumP (polsS …)) ≤ |ss|·Nb
    symSC, symSC_val      counted symS (value equals symS)
    symSC_le              cost ≤ |ss|·FC + |ss|·FT + (3·(Q−1) + 5)·(|ss|·Nb)   (Q = the top modulus lastD …)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB17

namespace LibAccSatCostB18
open LibAccGateI LibAccSubstI LibAccEvalI LibAccSatCostB7 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB16
  LibAccSatCostB17 LibAccSatCostB6 LibAccLayerC LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccTopMajC LibAccMajSum
  LibAccFold2 LibAccGoodMajor LibAccFoldI LibAccGateDeg LibAccSumSym LibAccTopMaj LibAccSymSeed LibAccDNBound LibAccSumFold

theorem dn_shape : ∀ (Gl : GL) (σ : Sig) (Bd : List (Nat × Nat)) (D N : Nat),
    DNfun2 (layT Gl σ) Bd D N = DNfun2 (layT Gl []) Bd D N
  | [], _, _, _, _ => rfl
  | (gs, k, _, _) :: Gl, σ, Bd, D, N => by
    show DNfun2 (layT Gl (tlS σ)) _ _ _ = DNfun2 (layT Gl []) _ _ _
    exact (dn_shape Gl (tlS σ) _ _ _).trans (dn_shape Gl [] _ _ _).symm

theorem normLe_pols (Gl : GL) (Bd : List (Nat × Nat)) (w N : Nat) (hN : 1 ≤ N) : ∀ ss : List Sig,
    AllS (fun σ => BdOK (layT Gl σ) Bd) ss →
    NormLe (DNfun2 (layT Gl []) Bd 1 N).2 (LibAccFqRounds.mapL (fun σ => (foldB2 (layT Gl σ) Bd 1 N (varI w)).1) ss)
  | [], _ => trivial
  | σ :: ss, ⟨h, hs⟩ => by
    have hb := (foldB2_bound (layT Gl σ) Bd 1 N (varI w) h (degLe_varI w) (Nat.le_trans (norm_varI1 w) hN)).2
    rw [dn_shape] at hb
    exact ⟨hb, normLe_pols Gl Bd w N hN ss hs⟩

theorem lenP_map {A : Type} (f : A → PolI) : ∀ l : List A, lenP (LibAccFqRounds.mapL f l) = LibAccTopOne.lenS l
  | [] => rfl
  | _ :: l => congrArg (· + 1) (lenP_map f l)

theorem norm_sum_le (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) : ∀ (ss : List Sig),
    AllS (fun σ => BdOK (layT Gl σ) Bd) ss →
    norm (sumP (polsS Gl Bd w ss)) ≤ LibAccTopOne.lenS ss * (DNfun2 (layT Gl []) Bd 1 (LibAccTopOne.lenS ss)).2
  | [], _ => Nat.zero_le _
  | σ :: ss, h => by
    have e := norm_sumP_le _ _ (normLe_pols Gl Bd w (LibAccTopOne.lenS (σ :: ss)) (Nat.le_add_left 1 _) (σ :: ss) h)
    rw [lenP_map] at e
    exact e

/-- the top modulus of symS. -/
def topQ (Gl : GL) (Bd : List (Nat × Nat)) (k : Nat) (ss : List Sig) : Nat :=
  lastD (sqNat (k + 1) (depth2 (LibAccTopOne.lenS ss))) (msOf Gl (tlB Bd) (1 * (3 ^ depth2 (LibAccTopOne.lenS ss) * (hdB Bd).1))
      (LibAccTopOne.lenS ss * aN (depth2 (LibAccTopOne.lenS ss)) (hdB Bd).2 ^ 1))

/-- **counted symS.** -/
def symSC (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (ss : List Sig) :
    List (List Nat) × Nat :=
  ((symC (sumP (polsC ((gs, k, n, t) :: Gl) Bd w (LibAccTopOne.lenS ss) ss).1) (topQ Gl Bd k ss - 1)).1,
   (polsC ((gs, k, n, t) :: Gl) Bd w (LibAccTopOne.lenS ss) ss).2 +
     nT (sumP (polsC ((gs, k, n, t) :: Gl) Bd w (LibAccTopOne.lenS ss) ss).1) +
     (symC (sumP (polsC ((gs, k, n, t) :: Gl) Bd w (LibAccTopOne.lenS ss) ss).1) (topQ Gl Bd k ss - 1)).2)

theorem symSC_val (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (ss : List Sig) :
    (symSC gs k n t Gl Bd w ss).1 = symS gs k n t Gl Bd w ss := by
  show (symC _ _).1 = _
  rw [sym_spec, ← polsS_eq]; rfl

/-- **Cost of symS.** -/
theorem symSC_le (a W : Nat) (ha : 1 ≤ a) (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat)
    (ss : List Sig) (hg : AllS (fun σ => GOK a W (layT ((gs, k, n, t) :: Gl) σ)) ss)
    (hb : AllS (fun σ => BdOK (layT ((gs, k, n, t) :: Gl) σ) Bd) ss) :
    (symSC gs k n t Gl Bd w ss).2 ≤
      LibAccTopOne.lenS ss * FC a W (shL ((gs, k, n, t) :: Gl) Bd 1 (LibAccTopOne.lenS ss)) 1 1 +
      LibAccTopOne.lenS ss * FT a W (shL ((gs, k, n, t) :: Gl) Bd 1 (LibAccTopOne.lenS ss)) 1 1 +
      (3 * (topQ Gl Bd k ss - 1) + 5) *
        (LibAccTopOne.lenS ss * (DNfun2 (layT ((gs, k, n, t) :: Gl) []) Bd 1 (LibAccTopOne.lenS ss)).2) := by
  have hp := pols_le a W ha ((gs, k, n, t) :: Gl) Bd w (LibAccTopOne.lenS ss) ss hg
  have hs := sumP_le _ _ hp.2
  rw [len_pols] at hs
  have hn := norm_sum_le ((gs, k, n, t) :: Gl) Bd w ss hb
  rw [polsS_eq] at hn
  have hc := symC_norm (sumP (polsC ((gs, k, n, t) :: Gl) Bd w (LibAccTopOne.lenS ss) ss).1) (topQ Gl Bd k ss - 1)
  exact Nat.add_le_add (Nat.add_le_add hp.1 hs) (Nat.le_trans hc (Nat.mul_le_mul_left _ hn))

end LibAccSatCostB18

#print axioms LibAccSatCostB18.dn_shape
#print axioms LibAccSatCostB18.normLe_pols
#print axioms LibAccSatCostB18.lenP_map
#print axioms LibAccSatCostB18.norm_sum_le
#print axioms LibAccSatCostB18.symSC_val
#print axioms LibAccSatCostB18.symSC_le
