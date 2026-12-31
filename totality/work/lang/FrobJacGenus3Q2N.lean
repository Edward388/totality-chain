/-
  lang/FrobJacGenus3Q2N — LGL Shimura step E9 (genus 3): the Jacobian over F_(q^2) from the point counts N_1, N_2, N_3 of
  the curve over F_q, F_(q^2), F_(q^3):
      36 #J(F_(q^2)) = (6 #J(F_q)) (6 #J'(F_q)) = RJ(N_1, N_2, N_3) · RT(N_1, N_2, N_3)                (jac_q2_from_counts3)
  with RJ, RT the right-hand sides of lang/FrobJacGenus3JacN.jac_from_counts3 and
  lang/FrobJacGenus3TwistN.twist_from_counts3 (through #J(F_(q^2)) = #J · #J', lang/FrobJacTwistP).
    jac_q2_from_counts3
  Lean 4 core plus lang/FrobJacGenus3JacN, lang/FrobJacGenus3TwistN; proofs by rewriting and lib_ring, no axioms.
-/
import lang.FrobJacGenus3JacN
import lang.FrobJacGenus3TwistN

namespace FrobJacGenus3Q2N

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **36 #J(F_(q^2)) from N_1, N_2, N_3.** -/
theorem jac_q2_from_counts3 (q : R) (p1 p2 p3 : R × R) (h : FrobJacPair.allQ K q [p1, p2, p3]) :
    K.mul (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one)) (FrobJacPair.prodP K (FrobJacPairN.powP K 2 [p1, p2, p3]))
    = K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q)))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2, p3]))))))))))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 3)) (K.neg (FrobCurveN.sumS K q 3 [p1, p2, p3]))))))))) (K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2, p3])))))))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul q (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))))))) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q)))) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2, p3]))))))))))) (K.mul (K.add K.one K.one) (K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 3)) (K.neg (FrobCurveN.sumS K q 3 [p1, p2, p3])))))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2, p3]))))))))))) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul q (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))))) := by
  rw [← FrobJacTwistP.twist_prod K [p1, p2, p3], FrobJacPair.jac_pair K q [p1, p2, p3] h,
    FrobJacTwistP.twist_count K q [p1, p2, p3] h]
  have e : K.mul (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one)) (K.mul (FrobJacPair.prodA K q [p1, p2, p3])
      (FrobJacPair.prodA K q (FrobJacTwistP.negP K [p1, p2, p3])))
    = K.mul (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (FrobJacPair.prodA K q [p1, p2, p3]))
      (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (FrobJacPair.prodA K q (FrobJacTwistP.negP K [p1, p2, p3]))) := by lib_ring
  rw [e, FrobJacGenus3JacN.jac_from_counts3 K q p1 p2 p3, FrobJacGenus3TwistN.twist_from_counts3 K q p1 p2 p3]

end

end FrobJacGenus3Q2N

#print axioms FrobJacGenus3Q2N.jac_q2_from_counts3
