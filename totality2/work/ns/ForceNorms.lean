/-
  ns/ForceNorms.lean — T37 cycle 1141 (goal G746): explicit truncation-uniform force norms, over an ordered field
  (integer modes, nonzero, distinct, |k|_∞ ≤ M + 1; Z ≤ A ≤ B ≤ B₄ ≤ B₅ the weighted energies Σ w^j|a|²):
    nrm_h1   Σ w |N(a,a)|² ≤ ι²·B·(cH·A),     cH = 2·3·135 + 2·135             (ForceH2, EnstH2)
    nrm_h2   Σ w²|N(a,a)|² ≤ ι²·B₄·(c₃·B),    c₃ = 8(9·135 + 135)              (ForceH3, EnstH3)
    nrm_h3   Σ w³|N(a,a)|² ≤ ι²·B₅·(c₄·B₄),   c₄ = 32(27·135 + 135)            (ForceH4, EnstH4)
  Under the small-data bounds νB_t ≤ Q₃, νB₄_t ≤ Q₄ and hν²B₅_t ≤ Q₄ these give the hypotheses of the defect chain
  (FDk.fd_scheme', LocalDefect.local_defect') uniformly in the step and the truncation.

  Lean 4 core plus ns/EnstH4 (and through it EnstH2, EnstH3, ForceH2–H4).
-/
import ns.EnstH4

namespace ForceNorms
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep ForceH2 ForceH3 Tri4 ForceH4 EnstH2 EnstH3 EnstH4

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem nrm_h1 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι : R) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l)
        (K.mul (cH K) (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have fh := force_h2 K O inv mul_inv h10 l kz hd h1 ι a
  have hS0 := S0_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := S1_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZA := Z_le_A K O kz h1 l a
  have nA : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have nB : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw p)) l
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nA hS1 hZA
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nA
  have inner := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two i1) (le_mul_nn K O.toCone _ _ _ two i2)
  refine le_trans' K O.toCone _ _ _ fh (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB inner)) ⟨K.zero, O.nn_zero, ?_⟩)
  unfold cH
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l = A
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l = B
  generalize castN K 135 = c
  lib_ring

include mul_inv h10 in
theorem nrm_h2 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι : R) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l)
        (K.mul (c3 K) (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have fh := force_h3 K O inv mul_inv h10 l kz hd h1 ι a
  have hS0 := S0h_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := S1h_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZB := Z_le_B K O kz h1 l a
  rw [Bform K kz l a] at hZB fh
  have nB : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) l
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nB hS1 hZB
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nB
  have inner := le_mul_nn K O.toCone _ _ _ (nn8 K O) (le_add' K O.toCone _ _ _ _ i1 i2)
  refine le_trans' K O.toCone _ _ _ fh (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB4 inner)) ⟨K.zero, O.nn_zero, ?_⟩)
  unfold c3
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l = B
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l = B4
  generalize castN K 135 = c
  generalize k8 K = e8
  generalize k9 K = e9
  lib_ring

include mul_inv h10 in
theorem nrm_h3 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι : R) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l)
        (K.mul (c4 K) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have fh := force_h4 K O inv mul_inv h10 l kz hd h1 ι a a
  rw [B5form K kz l a, B4form K kz l a] at fh
  have hS0 := S0f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := S1f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZB := Z_le_B4 K O kz h1 l a
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p)) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw3 p)) l
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nB4 hS1 hZB
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nB4
  have inner := le_mul_nn K O.toCone _ _ _ (nn32 K O) (le_add' K O.toCone _ _ _ _ i1 i2)
  refine le_trans' K O.toCone _ _ _ fh (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB5 inner)) ⟨K.zero, O.nn_zero, ?_⟩)
  unfold c4
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l = B4
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l = B5
  generalize castN K 135 = c
  generalize k32 K = e32
  generalize k27 K = e27
  lib_ring

end Gen

end ForceNorms

#print axioms ForceNorms.nrm_h1
#print axioms ForceNorms.nrm_h2
#print axioms ForceNorms.nrm_h3
