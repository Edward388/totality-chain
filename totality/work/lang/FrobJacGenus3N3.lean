/-
  lang/FrobJacGenus3N3 — LGL Shimura step E9 (genus 3): the count over F_(q^3) through σ_1, σ_2, σ_3. With three
  root pairs (traces a_1, a_2, a_3) and N_n = 1 + q^n − Σ s_n(a_i, q) (lang/FrobCurveN), s_3(a, q) = a^3 − 3 q a and
  Newton's identity Σ a_i^3 = σ_1^3 − 3 σ_1 σ_2 + 3 σ_3 give
      N_3 = 1 + q^3 − (σ_1^3 − 3 σ_1 σ_2 + 3 σ_3 − 3 q σ_1)                                        (n3_sym3)
  so with lang/FrobJacGenus3Sym the counts N_1, N_2, N_3 of a genus-3 curve determine σ_1, σ_2, σ_3 (when 2 and 3
  are invertible) and hence its zeta function.
    n3_sym3
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN

namespace FrobJacGenus3N3

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **N_3 = 1 + q^3 − (σ_1^3 − 3 σ_1 σ_2 + 3 σ_3 − 3 q σ_1).** -/
theorem n3_sym3 (q : R) (p1 p2 p3 : R × R) :
    K.add (K.add K.one (FrobTrace2.powR K q 3)) (K.neg (FrobCurveN.sumS K q 3 [p1, p2, p3])) = K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg (K.add (K.add (K.add (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))))))) := by
  show K.add (K.add K.one (K.mul q (K.mul q (K.mul q K.one))))
      (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p1.1 p1.2)))) (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p2.1 p2.2)))) (K.add (K.add (K.mul (K.add p3.1 p3.2) (K.add (K.mul (K.add p3.1 p3.2) (K.add p3.1 p3.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p3.1 p3.2)))) K.zero))))
    = K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg (K.add (K.add (K.add (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))))))
  lib_ring

end

end FrobJacGenus3N3

#print axioms FrobJacGenus3N3.n3_sym3
