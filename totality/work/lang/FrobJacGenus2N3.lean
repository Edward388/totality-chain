/-
  lang/FrobJacGenus2N3 — LGL Shimura step E9 (genus 2): the count over F_(q^3) through σ_1, σ_2. With
  σ_1 = a_1 + a_2, σ_2 = a_1 a_2 and N_n = 1 + q^n − Σ s_n(a_i, q) (lang/FrobCurveN), s_3(a, q) = a^3 − 3 q a gives
      N_3 = 1 + q^3 − σ_1^3 + 3 σ_1 σ_2 + 3 q σ_1                                                   (n3_sym)
  so with lang/FrobJacGenus2Rec the counts N_1, N_2 of a genus-2 curve determine N_3 (Newton's identities for two
  pairs of Frobenius roots).
    n3_sym
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN

namespace FrobJacGenus2N3

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **N_3 = 1 + q^3 − σ_1^3 + 3 σ_1 σ_2 + 3 q σ_1.** -/
theorem n3_sym (q : R) (p1 p2 : R × R) :
    K.add (K.add K.one (FrobTrace2.powR K q 3)) (K.neg (FrobCurveN.sumS K q 3 [p1, p2]))
    = K.add (K.add (K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))))
        (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) := by
  show K.add (K.add K.one (K.mul q (K.mul q (K.mul q K.one))))
      (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p1.1 p1.2)))) (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p2.1 p2.2)))) K.zero)))
    = K.add (K.add (K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))))
        (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))
  lib_ring

end

end FrobJacGenus2N3

#print axioms FrobJacGenus2N3.n3_sym
