/-
  lang/FrobJacGenus2N4 — LGL Shimura step E9 (genus 2): the count over F_(q^4) through σ_1, σ_2. With
  σ_1 = a_1 + a_2, σ_2 = a_1 a_2 and N_n = 1 + q^n − Σ s_n(a_i, q) (lang/FrobCurveN), s_4(a, q) = a^4 − 4 q a^2 + 2 q^2:
      N_4 = 1 + q^4 − (σ_1^4 − 4 σ_1^2 σ_2 + 2 σ_2^2 − 4 q σ_1^2 + 8 q σ_2 + 4 q^2)                (n4_sym)
  continuing lang/FrobJacGenus2N3 (Newton's identities for two pairs of Frobenius roots).
    n4_sym
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN

namespace FrobJacGenus2N4

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **N_4 = 1 + q^4 − (σ_1^4 − 4 σ_1^2 σ_2 + 2 σ_2^2 − 4 q σ_1^2 + 8 q σ_2 + 4 q^2).** -/
theorem n4_sym (q : R) (p1 p2 : R × R) :
    K.add (K.add K.one (FrobTrace2.powR K q 4)) (K.neg (FrobCurveN.sumS K q 4 [p1, p2]))
    = K.add (K.add K.one (K.mul q (K.mul q (K.mul q q)))) (K.neg (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))))) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul q (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q q)))) := by
  show K.add (K.add K.one (K.mul q (K.mul q (K.mul q (K.mul q K.one)))))
      (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p1.1 p1.2))))) (K.neg (K.mul q (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))))) (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p2.1 p2.2))))) (K.neg (K.mul q (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one))))))) K.zero)))
    = K.add (K.add K.one (K.mul q (K.mul q (K.mul q q)))) (K.neg (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))))) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul q (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q q))))
  lib_ring

end

end FrobJacGenus2N4

#print axioms FrobJacGenus2N4.n4_sym
