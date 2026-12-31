/-
  lang/FrobJacGenus2Sym — LGL Shimura step E9 (genus 2): the order of the Jacobian through the elementary symmetric
  functions of the traces. For two root pairs with traces a_1, a_2 (lang/FrobJacPair.prodA), with
  σ_1 = a_1 + a_2 and σ_2 = a_1 a_2:
      #J(F_q) = (1 + q)^2 − (1 + q) σ_1 + σ_2                                                       (jac_sym)
      N_1 = 1 + q − σ_1                                                                             (n1_sym)
  and the zeta numerator is P(T) = 1 − σ_1 T + (2q + σ_2) T^2 − q σ_1 T^3 + q^2 T^4               (zeta_sym)
  so q, N_1 and #J(F_q) determine σ_1, σ_2 and hence the whole zeta function of a genus-2 curve.
    jac_sym, n1_sym, zeta_sym
  Lean 4 core plus lang/FrobCurveN, lang/FrobJacFE; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN
import lang.FrobJacFE

namespace FrobJacGenus2Sym

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **#J(F_q) = (1 + q)^2 − (1 + q) σ_1 + σ_2.** -/
theorem jac_sym (q : R) (p1 p2 : R × R) :
    FrobJacPair.prodA K q [p1, p2]
    = K.add (K.add (K.mul (K.add K.one q) (K.add K.one q))
        (K.neg (K.mul (K.add K.one q) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))
        (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) := by
  show K.mul (K.add (K.add K.one q) (K.neg (K.add p1.1 p1.2)))
      (K.mul (K.add (K.add K.one q) (K.neg (K.add p2.1 p2.2))) K.one)
    = K.add (K.add (K.mul (K.add K.one q) (K.add K.one q))
        (K.neg (K.mul (K.add K.one q) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))
        (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))
  lib_ring

/-- **N_1 = 1 + q − σ_1.** -/
theorem n1_sym (q : R) (p1 p2 : R × R) :
    K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2]))
    = K.add (K.add K.one q) (K.neg (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) := by
  show K.add (K.add K.one (K.mul q K.one)) (K.neg (K.add (K.add p1.1 p1.2) (K.add (K.add p2.1 p2.2) K.zero)))
    = K.add (K.add K.one q) (K.neg (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))
  lib_ring

/-- **P(T) = 1 − σ_1 T + (2q + σ_2) T^2 − q σ_1 T^3 + q^2 T^4.** -/
theorem zeta_sym (q T : R) (p1 p2 : R × R) :
    FrobJacFE.prodZ K q T [p1, p2]
    = K.add (K.add (K.add (K.add K.one
        (K.neg (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) T)))
        (K.mul (K.add (K.add q q) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul T T)))
        (K.neg (K.mul (K.mul q (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul T (K.mul T T)))))
        (K.mul (K.mul q q) (K.mul (K.mul T T) (K.mul T T))) := by
  show K.mul (K.add (K.add K.one (K.neg (K.mul (K.add p1.1 p1.2) T))) (K.mul q (K.mul T T)))
      (K.mul (K.add (K.add K.one (K.neg (K.mul (K.add p2.1 p2.2) T))) (K.mul q (K.mul T T))) K.one)
    = K.add (K.add (K.add (K.add K.one
        (K.neg (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) T)))
        (K.mul (K.add (K.add q q) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul T T)))
        (K.neg (K.mul (K.mul q (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul T (K.mul T T)))))
        (K.mul (K.mul q q) (K.mul (K.mul T T) (K.mul T T)))
  lib_ring

end

end FrobJacGenus2Sym

#print axioms FrobJacGenus2Sym.jac_sym
#print axioms FrobJacGenus2Sym.n1_sym
#print axioms FrobJacGenus2Sym.zeta_sym
