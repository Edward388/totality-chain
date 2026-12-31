/-
  lang/FrobJacGenus2TwistN — LGL Shimura step E9 (genus 2): the quadratic twist from the point counts. With N_1, N_2
  the counts of the curve over F_q, F_(q^2) (lang/FrobCurveN) and #J' the twisted Jacobian (lang/FrobJacTwistP):
      2 #J'(F_q) = N_1^2 − 4 (1 + q) N_1 + N_2 + 4 + 6 q + 4 q^2                                    (twist_from_counts)
  the twist companion of lang/FrobJacGenus2.jac_g2 (2 #J = N_1^2 + N_2 − 2 q).
    twist_from_counts
  Lean 4 core plus lang/FrobCurveN, lang/FrobJacTwistP; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN
import lang.FrobJacTwistP

namespace FrobJacGenus2TwistN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **2 #J' = N_1^2 − 4 (1 + q) N_1 + N_2 + 4 + 6 q + 4 q^2.** -/
theorem twist_from_counts (q : R) (p1 p2 : R × R) :
    K.mul (K.add K.one K.one) (FrobJacPair.prodA K q (FrobJacTwistP.negP K [p1, p2])) = K.add (K.add (K.add (K.mul (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2]))) (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2])))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add K.one q) (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2]))))))) (K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2])))) (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q)) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q q))) := by
  show K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.neg p1.1) (K.neg p1.2)))) (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.neg p2.1) (K.neg p2.2)))) K.one)) = K.add (K.add (K.add (K.mul (K.add (K.add K.one (K.mul q K.one)) (K.neg (K.add (K.add p1.1 p1.2) (K.add (K.add p2.1 p2.2) K.zero)))) (K.add (K.add K.one (K.mul q K.one)) (K.neg (K.add (K.add p1.1 p1.2) (K.add (K.add p2.1 p2.2) K.zero))))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add K.one q) (K.add (K.add K.one (K.mul q K.one)) (K.neg (K.add (K.add p1.1 p1.2) (K.add (K.add p2.1 p2.2) K.zero)))))))) (K.add (K.add K.one (K.mul q (K.mul q K.one))) (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one)))) (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one)))) K.zero))))) (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q)) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q q)))
  lib_ring

end

end FrobJacGenus2TwistN

#print axioms FrobJacGenus2TwistN.twist_from_counts
