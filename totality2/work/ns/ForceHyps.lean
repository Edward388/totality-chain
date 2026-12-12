/-
  ns/ForceHyps.lean — T37 cycle 1191 (goal G768, piece 2): the force-norm hypotheses of the defect chain from energy
  bounds, over an ordered field. For a force N with the projection bounds Σ W|N|² ≤ Σ W|N(a,a)|² (W = w, w², w³):
    g1_le   Σ w |N|² ≤ ι²·E₃·(cH·E₂)              if B(a) ≤ E₃, A(a) ≤ E₂
    g2_le   Σ w²|N|² ≤ ι²·E₄·(c₃·E₃)              if B₄(a) ≤ E₄, B(a) ≤ E₃
    g3_le   k·ν²·Σ w³|N|² ≤ ι²·Q·(c₄·E₄)          if k·ν²·B₅(a) ≤ Q, B₄(a) ≤ E₄
    diff_le Σ V|N₀ − N₁|² ≤ 2ΣV|N₀|² + 2ΣV|N₁|²
  (ForceNorms.nrm_h1–h3 and monotonicity). These are the constants G₁, G₂ and, after dividing by ν², G₃ of
  FDk.fd_scheme' and E of LocalDefect.local_defect', uniform in the step and the truncation.

  Lean 4 core plus ns/ForceNorms.
-/
import ns.ForceNorms

namespace ForceHyps
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep ForceH2 ForceH3 Tri4 ForceH4 EnstH2 EnstH3 EnstH4 ForceNorms

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem cH_nn : O.nn (cH K) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  exact O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_add _ _ two (RatModel.nn_one' K O.toCone)) (RatModel.nn_cast K O.toCone 135)))
    (O.nn_mul _ _ two (RatModel.nn_cast K O.toCone 135))

include mul_inv h10 in
theorem g1_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι E3 E2 : R) (a N : I → V3 R)
    (hP : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N r) (N r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l))
    (hB : Le K O.toCone (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l) E3)
    (hA : Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l) E2) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N r) (N r))) l) (K.mul (K.mul ι ι) (K.mul E3 (K.mul (cH K) E2))) := by
  have n := nrm_h1 K O inv mul_inv h10 l kz hd h1 M hM ι a
  have nA : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have nB : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) l
  have m := TruncRate.mm K O _ _ _ _ nB (O.nn_mul _ _ (cH_nn K O) (TruncRate.nn_of_le K O _ _ nA hA)) hB
    (le_mul_nn K O.toCone _ _ _ (cH_nn K O) hA)
  exact le_trans' K O.toCone _ _ _ hP (le_trans' K O.toCone _ _ _ n (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) m))

theorem c3_nn : O.nn (c3 K) := O.nn_mul _ _ (nn8 K O) (O.nn_add _ _ (O.nn_mul _ _ (nn9 K O) (RatModel.nn_cast K O.toCone 135)) (RatModel.nn_cast K O.toCone 135))

theorem c4_nn : O.nn (c4 K) := O.nn_mul _ _ (nn32 K O) (O.nn_add _ _ (O.nn_mul _ _ (nn27 K O) (RatModel.nn_cast K O.toCone 135)) (RatModel.nn_cast K O.toCone 135))

include mul_inv h10 in
theorem g2_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι E4 E3 : R) (a N : I → V3 R)
    (hP : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N r) (N r))) l)
      (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l))
    (hB4 : Le K O.toCone (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l) E4)
    (hB : Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l) E3) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N r) (N r))) l) (K.mul (K.mul ι ι) (K.mul E4 (K.mul (c3 K) E3))) := by
  have n := nrm_h2 K O inv mul_inv h10 l kz hd h1 M hM ι a
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nB : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have m := TruncRate.mm K O _ _ _ _ nB4 (O.nn_mul _ _ (c3_nn K O) (TruncRate.nn_of_le K O _ _ nB hB)) hB4
    (le_mul_nn K O.toCone _ _ _ (c3_nn K O) hB)
  exact le_trans' K O.toCone _ _ _ hP (le_trans' K O.toCone _ _ _ n (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) m))

include mul_inv h10 in
theorem g3_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι k ν Q E4 : R) (hk : O.nn k) (hν : O.nn ν)
    (a N : I → V3 R)
    (hP : Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (N r) (N r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l))
    (hQ : Le K O.toCone (K.mul (K.mul k (K.mul ν ν))
      (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l)) Q)
    (hB4 : Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l) E4) :
    Le K O.toCone (K.mul (K.mul k (K.mul ν ν)) (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (N r) (N r))) l))
      (K.mul (K.mul ι ι) (K.mul Q (K.mul (c4 K) E4))) := by
  have n := nrm_h3 K O inv mul_inv h10 l kz hd h1 M hM ι a
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  have hkv : O.nn (K.mul k (K.mul ν ν)) := O.nn_mul _ _ hk (O.nn_sq ν)
  have a1 := le_mul_nn K O.toCone _ _ _ hkv (le_trans' K O.toCone _ _ _ hP n)
  have m := TruncRate.mm K O _ _ _ _ (O.nn_mul _ _ hkv nB5) (O.nn_mul _ _ (c4_nn K O) (TruncRate.nn_of_le K O _ _ nB4 hB4)) hQ
    (le_mul_nn K O.toCone _ _ _ (c4_nn K O) hB4)
  refine le_trans' K O.toCone _ _ _ a1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) m))
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l = B5
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l = B4
  generalize c4 K = c
  lib_ring

/-- Σ V|N₀ − N₁|² ≤ 2Σ V|N₀|² + 2Σ V|N₁|² -/
theorem diff_le (l : List I) (V : I → R) (hV : ∀ r, O.nn (V r)) (N0 N1 : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (V r) (dot3 K (EnstDiff.sub3 K (N0 r) (N1 r)) (EnstDiff.sub3 K (N0 r) (N1 r)))) l)
      (K.add (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (V r) (dot3 K (N0 r) (N0 r))) l))
        (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (V r) (dot3 K (N1 r) (N1 r))) l))) := by
  have t := lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (V r) _ _ (hV r)
    (sq2 K O (N0 r) (FourierGalerkin.neg3 K (N1 r)))) l
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩)
  · rw [add_zero']; rfl
  · rw [add_zero', ← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
    refine lsum_ext K _ _ (fun r => ?_) l
    show K.mul (V r) (K.add (K.mul (K.add K.one K.one) (dot3 K (N0 r) (N0 r)))
        (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.neg (N1 r).x) (K.neg (N1 r).x)) (K.mul (K.neg (N1 r).y) (K.neg (N1 r).y)))
          (K.mul (K.neg (N1 r).z) (K.neg (N1 r).z))))) = _
    show _ = K.add (K.mul (K.add K.one K.one) (K.mul (V r) (dot3 K (N0 r) (N0 r))))
      (K.mul (K.add K.one K.one) (K.mul (V r) (K.add (K.add (K.mul (N1 r).x (N1 r).x) (K.mul (N1 r).y (N1 r).y)) (K.mul (N1 r).z (N1 r).z))))
    lib_ring

end Gen

end ForceHyps

#print axioms ForceHyps.cH_nn
#print axioms ForceHyps.g1_le
#print axioms ForceHyps.c3_nn
#print axioms ForceHyps.c4_nn
#print axioms ForceHyps.g2_le
#print axioms ForceHyps.g3_le
#print axioms ForceHyps.diff_le
