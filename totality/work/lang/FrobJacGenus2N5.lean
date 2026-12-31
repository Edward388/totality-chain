/-
  lang/FrobJacGenus2N5 — LGL Shimura step E9 (genus 2): the count over F_(q^5) through σ_1, σ_2. With
  s_5(a, q) = a^5 − 5 q a^3 + 5 q^2 a and Newton's identities for two traces,
  p_3 = σ_1^3 − 3 σ_1 σ_2 and p_5 = σ_1^5 − 5 σ_1^3 σ_2 + 5 σ_1 σ_2^2:
      N_5 = 1 + q^5 − (p_5 − 5 q p_3 + 5 q^2 σ_1)                                                   (n5_sym)
  continuing lang/FrobJacGenus2N3, lang/FrobJacGenus2N4. Split into lemmas over atoms (s5_sum, newton2_p3,
  newton2_p5) and recombined by rewriting.
    s5_sum, newton2_p3, newton2_p5, n5_sym
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring on atoms and rewriting, no axioms.
-/
import lang.FrobCurveN

namespace FrobJacGenus2N5

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **Σ s_5(x_i, q) = Σ x_i^5 − 5 q Σ x_i^3 + 5 q^2 Σ x_i.** -/
theorem s5_sum (q x1 x2 : R) :
    (K.add (K.add (K.mul x1 (K.add (K.mul x1 (K.add (K.mul x1 (K.add (K.mul x1 x1) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q x1)))) (K.neg (K.mul q (K.add (K.mul x1 x1) (K.neg (K.mul q (K.add K.one K.one)))))))) (K.neg (K.mul q (K.add (K.mul x1 (K.add (K.mul x1 x1) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q x1)))))) (K.add (K.add (K.mul x2 (K.add (K.mul x2 (K.add (K.mul x2 (K.add (K.mul x2 x2) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q x2)))) (K.neg (K.mul q (K.add (K.mul x2 x2) (K.neg (K.mul q (K.add K.one K.one)))))))) (K.neg (K.mul q (K.add (K.mul x2 (K.add (K.mul x2 x2) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q x2)))))) K.zero)) = K.add (K.add (K.add (K.mul (K.mul x1 x1) (K.mul x1 (K.mul x1 x1))) (K.mul (K.mul x2 x2) (K.mul x2 (K.mul x2 x2)))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul q (K.add (K.mul x1 (K.mul x1 x1)) (K.mul x2 (K.mul x2 x2))))))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul q q) (K.add x1 x2))) := by
  lib_ring

/-- **Newton (two variables): x_1^3 + x_2^3 = e_1^3 − 3 e_1 e_2.** -/
theorem newton2_p3 (x1 x2 : R) : (K.add (K.mul x1 (K.mul x1 x1)) (K.mul x2 (K.mul x2 x2))) = (K.add (K.mul (K.add x1 x2) (K.mul (K.add x1 x2) (K.add x1 x2))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add x1 x2) (K.mul x1 x2))))) := by
  lib_ring

/-- **Newton (two variables): x_1^5 + x_2^5 = e_1^5 − 5 e_1^3 e_2 + 5 e_1 e_2^2.** -/
theorem newton2_p5 (x1 x2 : R) : (K.add (K.mul (K.mul x1 x1) (K.mul x1 (K.mul x1 x1))) (K.mul (K.mul x2 x2) (K.mul x2 (K.mul x2 x2)))) = (K.add (K.add (K.mul (K.mul (K.add x1 x2) (K.add x1 x2)) (K.mul (K.add x1 x2) (K.mul (K.add x1 x2) (K.add x1 x2)))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add x1 x2) (K.mul (K.add x1 x2) (K.add x1 x2))) (K.mul x1 x2))))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.add x1 x2) (K.mul (K.mul x1 x2) (K.mul x1 x2))))) := by
  lib_ring

/-- **N_5 = 1 + q^5 − (p_5 − 5 q p_3 + 5 q^2 σ_1) through σ_1, σ_2.** -/
theorem n5_sym (q : R) (p1 p2 : R × R) :
    K.add (K.add K.one (FrobTrace2.powR K q 5)) (K.neg (FrobCurveN.sumS K q 5 [p1, p2])) = K.add (K.add K.one (K.mul (K.mul q q) (K.mul q (K.mul q q)))) (K.neg (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul q (K.add (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))))))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul q q) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))) := by
  show K.add (K.add K.one (K.mul q (K.mul q (K.mul q (K.mul q (K.mul q K.one)))))) (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p1.1 p1.2))))) (K.neg (K.mul q (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one)))))))) (K.neg (K.mul q (K.add (K.mul (K.add p1.1 p1.2) (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p1.1 p1.2))))))) (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p2.1 p2.2))))) (K.neg (K.mul q (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one)))))))) (K.neg (K.mul q (K.add (K.mul (K.add p2.1 p2.2) (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one))))) (K.neg (K.mul q (K.add p2.1 p2.2))))))) K.zero))) = K.add (K.add K.one (K.mul (K.mul q q) (K.mul q (K.mul q q)))) (K.neg (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul q (K.add (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)))))))))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul q q) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))))
  have hq : K.mul q (K.mul q (K.mul q (K.mul q (K.mul q K.one)))) = K.mul (K.mul q q) (K.mul q (K.mul q q)) := by lib_ring
  rw [hq, s5_sum K q (K.add p1.1 p1.2) (K.add p2.1 p2.2), newton2_p5 K (K.add p1.1 p1.2) (K.add p2.1 p2.2), newton2_p3 K (K.add p1.1 p1.2) (K.add p2.1 p2.2)]

end

end FrobJacGenus2N5

#print axioms FrobJacGenus2N5.s5_sum
#print axioms FrobJacGenus2N5.newton2_p3
#print axioms FrobJacGenus2N5.newton2_p5
#print axioms FrobJacGenus2N5.n5_sym
