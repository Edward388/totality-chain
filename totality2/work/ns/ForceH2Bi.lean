/-
  ns/ForceH2Bi.lean — T37 cycle 1101 (goal G717, piece b4): the H¹-weighted Galerkin force bound for two different
  inputs, uniform in the truncation, over an ordered field (integer modes, nonzero, distinct on l; w = |k|²):
    force_h2_bi   Σ_r w_r|N_r(u,v)|² ≤ ι²·B(u)·(2·S₁·Z(v) + 2·S₀·A(v)),
  B(u) = Σ w³|u|², Z(v) = Σ w|v|², A(v) = Σ w²|v|², S₁, S₀ as in ForceH2 (≤ 3·135, 135 by EnstH2).
  For the force difference N(a,a) − N(b,b) = N(a − b, a) + N(b, a − b) in the step-size defect.

  Lean 4 core plus ns/ForceH2.
-/
import ns.ForceH2

namespace ForceH2Bi
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound ForceH2

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem force_h2_bi (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u v : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (u p) (u p))) l)
        (K.add (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))
          (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l)))))) := by
  have T := total_sobW K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) u v
    (fun p => cube3 K (nn K kz p)) (fun p => cube3 K (ivn K inv kz p)) (wt K kz) (fun r => dot3_nn K O.toCone _)
    (fun p q r => delta_tri K O.toCone kz p q r) (delta01 K kz) (munu3 K O inv mul_inv h10 kz h1)
    (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
  refine le_trans' K O.toCone _ _ _ T ?_
  have hH := lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (mu6_le K O kz p) (dot3_nn K O.toCone (u p))) l
  -- the double sum factors
  have e : lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p)))
        (K.add (K.add (wt K kz p) (wt K kz p)) (K.add (wt K kz q) (wt K kz q))))
        (K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (v q) (v q)))) l) l
      = K.add (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))
          (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l))) := by
    rw [← double_factor, ← double_factor, ← lsum_add]
    apply lsum_ext; intro p
    rw [← lsum_add]
    apply lsum_ext; intro q
    show _ = K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p))
        (K.mul (wt K kz q) (dot3 K (v q) (v q)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p)))
        (K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q)))))
    show K.mul (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p)))
        (K.add (K.add (wt K kz p) (wt K kz p)) (K.add (wt K kz q) (wt K kz q))))
        (K.mul (wt K kz q) (dot3 K (v q) (v q))) = _
    lib_ring
  rw [e]
  have nS : O.nn (K.add (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))
          (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l)))) := by
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    exact O.nn_add _ _
      (O.nn_mul _ _ two (O.nn_mul _ _ (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)
        (lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l)))
      (O.nn_mul _ _ two (O.nn_mul _ _ (lsum_nn K O.toCone _ (fun p => O.nn_sq _) l)
        (lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)))
  exact le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (ForceSob.le_mul_right' K O.toCone hH nS)

end Gen

end ForceH2Bi

#print axioms ForceH2Bi.force_h2_bi
