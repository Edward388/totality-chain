/-
  lang/FrobJacGenus2Q2N — LGL Shimura step E9 (genus 2): the Jacobian over F_(q^2) from the point counts N_1, N_2:
      4 #J(F_(q^2)) = (2 #J(F_q)) (2 #J'(F_q)) = (N_1^2 + N_2 − 2 q) (N_1^2 − 4 (1 + q) N_1 + N_2 + 4 + 6 q + 4 q^2)   (jac_q2_from_counts)
  (lang/FrobJacGenus2.jac_g2, lang/FrobJacGenus2TwistN.twist_from_counts, #J(F_(q^2)) = #J · #J' of lang/FrobJacTwistP).
    jac_q2_from_counts
  Lean 4 core plus lang/FrobJacGenus2, lang/FrobJacGenus2TwistN; proofs by rewriting and lib_ring, no axioms.
-/
import lang.FrobJacGenus2
import lang.FrobJacGenus2TwistN

namespace FrobJacGenus2Q2N

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **4 #J(F_(q^2)) from N_1, N_2.** -/
theorem jac_q2_from_counts (q : R) (p1 p2 : R × R) (h : FrobJacPair.allQ K q [p1, p2]) :
    K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (FrobJacPair.prodP K (FrobJacPairN.powP K 2 [p1, p2]))
    = K.mul (K.add (K.add (K.mul (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2]))) (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2])))) (K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2])))) (K.neg (K.mul (K.add K.one K.one) q))) (K.add (K.add (K.add (K.mul (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2]))) (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2])))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add K.one q) (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2]))))))) (K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2])))) (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q)) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q q)))) := by
  rw [← FrobJacTwistP.twist_prod K [p1, p2], FrobJacPair.jac_pair K q [p1, p2] h,
    FrobJacTwistP.twist_count K q [p1, p2] h]
  have e : K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (FrobJacPair.prodA K q [p1, p2])
      (FrobJacPair.prodA K q (FrobJacTwistP.negP K [p1, p2])))
    = K.mul (K.mul (K.add K.one K.one) (FrobJacPair.prodA K q [p1, p2]))
      (K.mul (K.add K.one K.one) (FrobJacPair.prodA K q (FrobJacTwistP.negP K [p1, p2]))) := by lib_ring
  rw [e, FrobJacGenus2.jac_g2 K q p1 p2, FrobJacGenus2TwistN.twist_from_counts K q p1 p2]

end

end FrobJacGenus2Q2N

#print axioms FrobJacGenus2Q2N.jac_q2_from_counts
