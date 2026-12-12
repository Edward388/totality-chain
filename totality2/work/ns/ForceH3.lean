/-
  ns/ForceH3.lean — T37 cycle 1091 (goal G717 preparation): the H³-level Galerkin force bound, uniform in the
  truncation, over an ordered field. For integer modes (nonzero, distinct on l), w_r = |k_r|²:
    force_h3   Σ_r w_r²|N_r(a,a)|² ≤ ι²·B₄·(8·(S₁·Z + S₀·B)),   B₄ = Σ w⁴|a|²,  B = Σ w³|a|²,
  with S₁ = Σ_p |k_p|_∞^{−8}w_p² and S₀ = Σ_p |k_p|_∞^{−8}.
  ForceSobW.total_sobWc with W = |k|⁴, c = 8 (Tri4.delta_tri4), μ = |k|_∞⁴.

  Lean 4 core plus ns/ForceH2, ns/Tri4, ns/ForceSobW (total_sobWc).
-/
import ns.ForceH2
import ns.Tri4

namespace ForceH3
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound ForceH2 Tri4 LatticeStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include O mul_inv h10 in
theorem munu4 (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    K.mul (p4 K (nn K kz p)) (p4 K (ivn K inv kz p)) = K.one := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  unfold p4
  calc _ = K.mul (K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p)))
        (K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p))) := by lib_ring
    _ = K.one := by rw [e]; lib_ring

/-- n⁸ ≤ w⁴ -/
theorem mu8_le (kz : I → Mode) (p : I) :
    Le K O.toCone (K.mul (p4 K (nn K kz p)) (p4 K (nn K kz p)))
      (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) := by
  have h := nrm_le_dot K O.toCone (kz p)
  have hn : O.nn (K.mul (nn K kz p) (nn K kz p)) := O.nn_sq _
  have hw : O.nn (wt K kz p) := dot3_nn K O.toCone _
  have s2 := EnstLocal.sq_mono K O _ _ hn hw h
  have s4 := EnstLocal.sq_mono K O _ _ (O.nn_sq _) (O.nn_sq _) s2
  have e : K.mul (p4 K (nn K kz p)) (p4 K (nn K kz p))
      = K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p)))
          (K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) := by unfold p4; lib_ring
  rw [e]; exact s4

include mul_inv h10 in
theorem force_h3 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l)
        (K.mul (k8 K) (K.add
          (K.mul (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l))
          (K.mul (lsum K (fun p => K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (K.mul (wt K kz q) (wt K kz q)) (wt K kz q)) (dot3 K (a q) (a q))) l)))))) := by
  have T := total_sobWc K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) a a
    (fun p => p4 K (nn K kz p)) (fun p => p4 K (ivn K inv kz p)) (fun r => K.mul (wt K kz r) (wt K kz r))
    (fun r => O.nn_sq _) (k8 K) (by unfold k8; exact O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))) (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))))
    (fun p q r => delta_tri4 K O kz p q r) (delta01 K kz) (munu4 K O inv mul_inv h10 kz h1)
    (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
  refine le_trans' K O.toCone _ _ _ T ?_
  have hH := lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (mu8_le K O kz p) (dot3_nn K O.toCone (a p))) l
  have e : lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p)))
        (K.mul (k8 K) (K.add (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz q) (wt K kz q)))))
        (K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (a q) (a q)))) l) l
      = K.mul (k8 K) (K.add
          (K.mul (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l))
          (K.mul (lsum K (fun p => K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (K.mul (wt K kz q) (wt K kz q)) (wt K kz q)) (dot3 K (a q) (a q))) l))) := by
    have d1 := double_factor K l (k8 K) (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p)))
      (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q)))
    have d2 := double_factor K l (k8 K) (fun p => K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p)))
      (fun q => K.mul (K.mul (K.mul (wt K kz q) (wt K kz q)) (wt K kz q)) (dot3 K (a q) (a q)))
    rw [show K.mul (k8 K) (K.add (K.mul (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l))
          (K.mul (lsum K (fun p => K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (K.mul (wt K kz q) (wt K kz q)) (wt K kz q)) (dot3 K (a q) (a q))) l)))
        = K.add (K.mul (k8 K) (K.mul (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))
          (K.mul (k8 K) (K.mul (lsum K (fun p => K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (K.mul (wt K kz q) (wt K kz q)) (wt K kz q)) (dot3 K (a q) (a q))) l))) by lib_ring,
      ← d1, ← d2, ← lsum_add]
    apply lsum_ext; intro p
    rw [← lsum_add]
    apply lsum_ext; intro q
    show K.mul (K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p)))
        (K.mul (k8 K) (K.add (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz q) (wt K kz q)))))
        (K.mul (wt K kz q) (dot3 K (a q) (a q))) = _
    lib_ring
  rw [e]
  have nk8 : O.nn (k8 K) := by
    unfold k8; exact O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))) (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)))
  have nS : O.nn (K.mul (k8 K) (K.add
          (K.mul (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l))
          (K.mul (lsum K (fun p => K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (K.mul (wt K kz q) (wt K kz q)) (wt K kz q)) (dot3 K (a q) (a q))) l)))) :=
    O.nn_mul _ _ nk8 (O.nn_add _ _
      (O.nn_mul _ _ (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) l)
        (lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l))
      (O.nn_mul _ _ (lsum_nn K O.toCone _ (fun p => O.nn_sq _) l)
        (lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) l)))
  exact le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (ForceSob.le_mul_right' K O.toCone hH nS)

end Gen

end ForceH3


#print axioms ForceH3.munu4
#print axioms ForceH3.mu8_le
#print axioms ForceH3.force_h3
