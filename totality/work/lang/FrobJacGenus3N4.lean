/-
  lang/FrobJacGenus3N4 — LGL Shimura step E9 (genus 3): the count over F_(q^4) through σ_1, σ_2, σ_3. With
  s_4(a, q) = a^4 − 4 q a^2 + 2 q^2, Newton's identities p_2 = σ_1^2 − 2 σ_2 and
  p_4 = σ_1^4 − 4 σ_1^2 σ_2 + 2 σ_2^2 + 4 σ_1 σ_3 for three traces:
      N_4 = 1 + q^4 − (p_4 − 4 q p_2 + 6 q^2)                                                       (n4_sym3)
  continuing lang/FrobJacGenus3Sym, lang/FrobJacGenus3N3. The identity is split into lemmas over atoms (s4_sum,
  newton_p2, newton_p4) and recombined by rewriting, to keep each kernel check small.
    s4_sum, newton_p2, newton_p4, n4_sym3
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring on atoms and rewriting, no axioms.
-/
import lang.FrobCurveN

namespace FrobJacGenus3N4

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **Σ s_4(x_i, q) = Σ x_i^4 − 4 q Σ x_i^2 + 6 q^2.** -/
theorem s4_sum (q x1 x2 x3 : R) :
    (K.add (K.add (K.mul x1 (K.add (K.mul x1 (K.add (K.mul x1 x1) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q x1)))) (K.neg (K.mul q (K.add (K.mul x1 x1) (K.neg (K.mul q (K.add K.one K.one))))))) (K.add (K.add (K.mul x2 (K.add (K.mul x2 (K.add (K.mul x2 x2) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q x2)))) (K.neg (K.mul q (K.add (K.mul x2 x2) (K.neg (K.mul q (K.add K.one K.one))))))) (K.add (K.add (K.mul x3 (K.add (K.mul x3 (K.add (K.mul x3 x3) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q x3)))) (K.neg (K.mul q (K.add (K.mul x3 x3) (K.neg (K.mul q (K.add K.one K.one))))))) K.zero))) = K.add (K.add (K.add (K.add (K.mul (K.mul x1 x1) (K.mul x1 x1)) (K.mul (K.mul x2 x2) (K.mul x2 x2))) (K.mul (K.mul x3 x3) (K.mul x3 x3))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q (K.add (K.add (K.mul x1 x1) (K.mul x2 x2)) (K.mul x3 x3)))))) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul q q)) := by
  lib_ring

/-- **Newton: Σ x_i^2 = e_1^2 − 2 e_2.** -/
theorem newton_p2 (x1 x2 x3 : R) : (K.add (K.add (K.mul x1 x1) (K.mul x2 x2)) (K.mul x3 x3)) = (K.add (K.mul (K.add (K.add x1 x2) x3) (K.add (K.add x1 x2) x3)) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.mul x1 x2) (K.mul x1 x3)) (K.mul x2 x3))))) := by
  lib_ring

/-- **Newton: Σ x_i^4 = e_1^4 − 4 e_1^2 e_2 + 2 e_2^2 + 4 e_1 e_3.** -/
theorem newton_p4 (x1 x2 x3 : R) : (K.add (K.add (K.mul (K.mul x1 x1) (K.mul x1 x1)) (K.mul (K.mul x2 x2) (K.mul x2 x2))) (K.mul (K.mul x3 x3) (K.mul x3 x3))) = (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add x1 x2) x3) (K.add (K.add x1 x2) x3)) (K.mul (K.add (K.add x1 x2) x3) (K.add (K.add x1 x2) x3))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.add (K.add x1 x2) x3) (K.add (K.add x1 x2) x3)) (K.add (K.add (K.mul x1 x2) (K.mul x1 x3)) (K.mul x2 x3)))))) (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (K.mul x1 x2) (K.mul x1 x3)) (K.mul x2 x3)) (K.add (K.add (K.mul x1 x2) (K.mul x1 x3)) (K.mul x2 x3))))) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add (K.add x1 x2) x3) (K.mul (K.mul x1 x2) x3)))) := by
  lib_ring

/-- **N_4 = 1 + q^4 − (p_4 − 4 q p_2 + 6 q^2) through σ_1, σ_2, σ_3.** -/
theorem n4_sym3 (q : R) (p1 p2 p3 : R × R) :
    K.add (K.add K.one (FrobTrace2.powR K q 4)) (K.neg (FrobCurveN.sumS K q 4 [p1, p2, p3])) = K.add (K.add K.one (K.mul q (K.mul q (K.mul q q)))) (K.neg (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))))) (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))))) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q (K.add (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))))))))) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul q q)))) := by
  show K.add (K.add K.one (K.mul q (K.mul q (K.mul q (K.mul q K.one))))) (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p1.1 p1.2))))) (K.neg (K.mul q (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))))) (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p2.1 p2.2))))) (K.neg (K.mul q (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one))))))) (K.add (K.add (K.mul (K.add p3.1 p3.2) (K.add (K.mul (K.add p3.1 p3.2) (K.add (K.mul (K.add p3.1 p3.2) (K.add p3.1 p3.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p3.1 p3.2))))) (K.neg (K.mul q (K.add (K.mul (K.add p3.1 p3.2) (K.add p3.1 p3.2)) (K.neg (K.mul q (K.add K.one K.one))))))) K.zero)))) = K.add (K.add K.one (K.mul q (K.mul q (K.mul q q)))) (K.neg (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))))) (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))))) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul q (K.add (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))))))))) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul q q))))
  have hq : K.mul q (K.mul q (K.mul q (K.mul q K.one))) = K.mul q (K.mul q (K.mul q q)) := by lib_ring
  rw [hq, s4_sum K q (K.add p1.1 p1.2) (K.add p2.1 p2.2) (K.add p3.1 p3.2), newton_p4 K (K.add p1.1 p1.2) (K.add p2.1 p2.2) (K.add p3.1 p3.2), newton_p2 K (K.add p1.1 p1.2) (K.add p2.1 p2.2) (K.add p3.1 p3.2)]

end

end FrobJacGenus3N4

#print axioms FrobJacGenus3N4.s4_sum
#print axioms FrobJacGenus3N4.newton_p2
#print axioms FrobJacGenus3N4.newton_p4
#print axioms FrobJacGenus3N4.n4_sym3
