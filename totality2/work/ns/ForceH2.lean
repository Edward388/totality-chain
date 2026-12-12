/-
  ns/ForceH2.lean — T37 cycle 1067 (goal G656b, piece iv-b): the H²-level Galerkin force bound, uniform in the
  truncation, over an ordered field. For integer modes (nonzero, distinct on l), w_r = |k_r|²:
    force_h2   Σ_r w_r|N_r(a,a)|² ≤ ι²·B·(2·S₁·Z + 2·S₀·A),   B = Σ w³|a|²,  Z = Σ w|a|²,  A = Σ w²|a|²,
  with S₁ = Σ_p |k_p|_∞^{−6}w_p and S₀ = Σ_p |k_p|_∞^{−6} (each bounded by a multiple of 135 via LatticeBound; next).
  ForceSobW.total_sobW with μ = |k|_∞³, the triad triangle inequality (CastZAdd.delta_tri), |k|_∞² ≤ |k|² ≤ 3|k|_∞².

  Lean 4 core plus ns/ForceSobW, ns/CastZAdd, ns/WeightH2, ns/ForceTwoScale, ns/ForceUniform.
-/
import ns.ForceSobW
import ns.CastZAdd
import ns.WeightH2
import ns.ForceTwoScale
import ns.TruncRate

namespace ForceH2
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def cube3 (x : R) : R := K.mul (K.mul x x) x

include O mul_inv h10 in
theorem munu3 (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    K.mul (cube3 K (nn K kz p)) (cube3 K (ivn K inv kz p)) = K.one := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  unfold cube3
  calc _ = K.mul (K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p)))
        (K.mul (nn K kz p) (ivn K inv kz p)) := by lib_ring
    _ = K.one := by rw [e]; lib_ring

/-- the u-side weight: n⁶|a|² ≤ w³|a|² -/
theorem mu6_le (kz : I → Mode) (p : I) :
    Le K O.toCone (K.mul (cube3 K (nn K kz p)) (cube3 K (nn K kz p)))
      (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) := by
  have h := nrm_le_dot K O.toCone (kz p)
  have hn : O.nn (K.mul (nn K kz p) (nn K kz p)) := O.nn_sq _
  have hw : O.nn (wt K kz p) := dot3_nn K O.toCone _
  have s2 := EnstLocal.sq_mono K O _ _ hn hw h
  have s3 := TruncRate.mm K O _ _ _ _ (O.nn_mul _ _ hn hn) hw s2 h
  have e : K.mul (cube3 K (nn K kz p)) (cube3 K (nn K kz p))
      = K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p)) := by
    unfold cube3; lib_ring
  rw [e]; exact s3

include mul_inv h10 in
theorem force_h2 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l)
        (K.add (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))
          (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (a q) (a q))) l)))))) := by
  have T := total_sobW K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) a a
    (fun p => cube3 K (nn K kz p)) (fun p => cube3 K (ivn K inv kz p)) (wt K kz) (fun r => dot3_nn K O.toCone _)
    (fun p q r => delta_tri K O.toCone kz p q r) (delta01 K kz) (munu3 K O inv mul_inv h10 kz h1)
    (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
  refine le_trans' K O.toCone _ _ _ T ?_
  have hH := lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (mu6_le K O kz p) (dot3_nn K O.toCone (a p))) l
  -- the double sum factors
  have e : lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p)))
        (K.add (K.add (wt K kz p) (wt K kz p)) (K.add (wt K kz q) (wt K kz q))))
        (K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (a q) (a q)))) l) l
      = K.add (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))
          (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (a q) (a q))) l))) := by
    rw [← double_factor, ← double_factor, ← lsum_add]
    apply lsum_ext; intro p
    rw [← lsum_add]
    apply lsum_ext; intro q
    show _ = K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p))
        (K.mul (wt K kz q) (dot3 K (a q) (a q)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p)))
        (K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (a q) (a q)))))
    show K.mul (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p)))
        (K.add (K.add (wt K kz p) (wt K kz p)) (K.add (wt K kz q) (wt K kz q))))
        (K.mul (wt K kz q) (dot3 K (a q) (a q))) = _
    lib_ring
  rw [e]
  have nS : O.nn (K.add (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))
          (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (a q) (a q))) l)))) := by
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    exact O.nn_add _ _
      (O.nn_mul _ _ two (O.nn_mul _ _ (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)
        (lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l)))
      (O.nn_mul _ _ two (O.nn_mul _ _ (lsum_nn K O.toCone _ (fun p => O.nn_sq _) l)
        (lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)))
  exact le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (ForceSob.le_mul_right' K O.toCone hH nS)

end Gen

end ForceH2

#print axioms ForceH2.munu3
#print axioms ForceH2.mu6_le
#print axioms ForceH2.force_h2
