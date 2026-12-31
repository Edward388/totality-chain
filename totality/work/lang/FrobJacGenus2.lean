/-
  lang/FrobJacGenus2 — LGL Shimura step E9 (genus 2): the order of the Jacobian from the point counts of the curve.
  For two root pairs with traces a_1, a_2 (lang/FrobJacPair.prodA, lang/FrobCurveN.sumS), with N_n = 1 + q^n −
  Σ s_n(a_i, q) the points of the curve over F_(q^n):
      2 #J(F_q) = N_1^2 + N_2 − 2 q                                                                 (jac_g2)
  the classical genus-2 formula #J(F_q) = (N_1^2 + N_2)/2 − q, written without division.
    jac_g2
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN

namespace FrobJacGenus2

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **2 #J(F_q) = N_1^2 + N_2 − 2 q in genus 2.** -/
theorem jac_g2 (q : R) (p1 p2 : R × R) :
    K.mul (K.add K.one K.one) (FrobJacPair.prodA K q [p1, p2])
    = K.add (K.add
        (K.mul (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2])))
               (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2]))))
        (K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2]))))
        (K.neg (K.mul (K.add K.one K.one) q)) := by
  show K.mul (K.add K.one K.one)
      (K.mul (K.add (K.add K.one q) (K.neg (K.add p1.1 p1.2)))
        (K.mul (K.add (K.add K.one q) (K.neg (K.add p2.1 p2.2))) K.one))
    = K.add (K.add
        (K.mul (K.add (K.add K.one (K.mul q K.one)) (K.neg (K.add (K.add p1.1 p1.2) (K.add (K.add p2.1 p2.2) K.zero))))
               (K.add (K.add K.one (K.mul q K.one)) (K.neg (K.add (K.add p1.1 p1.2) (K.add (K.add p2.1 p2.2) K.zero)))))
        (K.add (K.add K.one (K.mul q (K.mul q K.one))) (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one)))) (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one)))) K.zero)))))
        (K.neg (K.mul (K.add K.one K.one) q))
  lib_ring

end

end FrobJacGenus2

#print axioms FrobJacGenus2.jac_g2
