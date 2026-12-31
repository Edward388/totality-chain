/-
  lang/FrobJacGenus3Sym — LGL Shimura step E9 (genus 3): the Jacobian and the count over F_(q^2) through the
  elementary symmetric functions σ_1, σ_2, σ_3 of the traces a_1, a_2, a_3 (three root pairs, lang/FrobJacPair):
      #J(F_q) = (1 + q)^3 − (1 + q)^2 σ_1 + (1 + q) σ_2 − σ_3                                       (jac_sym3)
      N_1 = 1 + q − σ_1                                                                             (n1_sym3)
      N_2 = 1 + q^2 − (σ_1^2 − 2 σ_2 − 6 q)                                                         (n2_sym3)
  (the genus-3 analogue of lang/FrobJacGenus2Sym).
    jac_sym3, n1_sym3, n2_sym3
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN

namespace FrobJacGenus3Sym

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **#J(F_q) = (1 + q)^3 − (1 + q)^2 σ_1 + (1 + q) σ_2 − σ_3.** -/
theorem jac_sym3 (q : R) (p1 p2 p3 : R × R) :
    FrobJacPair.prodA K q [p1, p2, p3] = K.add (K.add (K.add (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q))) (K.neg (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))))) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))) (K.neg (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) := by
  show K.mul (K.add (K.add K.one q) (K.neg (K.add p1.1 p1.2))) (K.mul (K.add (K.add K.one q) (K.neg (K.add p2.1 p2.2))) (K.mul (K.add (K.add K.one q) (K.neg (K.add p3.1 p3.2))) K.one)) = K.add (K.add (K.add (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q))) (K.neg (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))))) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))) (K.neg (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))
  lib_ring

/-- **N_1 = 1 + q − σ_1.** -/
theorem n1_sym3 (q : R) (p1 p2 p3 : R × R) :
    K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))
    = K.add (K.add K.one q) (K.neg (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) := by
  show K.add (K.add K.one (K.mul q K.one)) (K.neg (K.add (K.add p1.1 p1.2) (K.add (K.add p2.1 p2.2) (K.add (K.add p3.1 p3.2) K.zero))))
    = K.add (K.add K.one q) (K.neg (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))
  lib_ring

/-- **N_2 = 1 + q^2 − (σ_1^2 − 2 σ_2 − 6 q).** -/
theorem n2_sym3 (q : R) (p1 p2 p3 : R × R) :
    K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2, p3])) = K.add (K.add K.one (K.mul q q)) (K.neg (K.add (K.add (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q)))) := by
  show K.add (K.add K.one (K.mul q (K.mul q K.one)))
      (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one)))) (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one)))) (K.add (K.add (K.mul (K.add p3.1 p3.2) (K.add p3.1 p3.2)) (K.neg (K.mul q (K.add K.one K.one)))) K.zero))))
    = K.add (K.add K.one (K.mul q q)) (K.neg (K.add (K.add (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))))
  lib_ring

end

end FrobJacGenus3Sym

#print axioms FrobJacGenus3Sym.jac_sym3
#print axioms FrobJacGenus3Sym.n1_sym3
#print axioms FrobJacGenus3Sym.n2_sym3
