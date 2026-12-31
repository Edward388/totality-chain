/-
  lang/FrobJacGenus3JacN — LGL Shimura step E9 (genus 3): the Jacobian from the point counts. With N_1, N_2, N_3 the
  counts of a genus-3 curve over F_q, F_(q^2), F_(q^3), S = 1 + q − N_1 (= σ_1) and D = S^2 − 6 q − (1 + q^2 − N_2) (= 2 σ_2):
      6 #J(F_q) = 6 u^3 − 6 u^2 S + 3 u D − 2 (1 + q^3 − N_3) + 2 S^3 − 3 S D − 6 q S,   u = 1 + q        (jac_from_counts3)
  (lang/FrobJacGenus3Sym, lang/FrobJacGenus3N3; the genus-3 analogue of lang/FrobJacGenus2.jac_g2). The identity is
  proved over atoms σ_1, σ_2, σ_3 (jac_core3) and recombined by rewriting.
    jac_core3, jac_from_counts3
  Lean 4 core plus lang/FrobJacGenus3Sym, lang/FrobJacGenus3N3; proofs by lib_ring on atoms and rewriting, no axioms.
-/
import lang.FrobJacGenus3Sym
import lang.FrobJacGenus3N3

namespace FrobJacGenus3JacN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **The identity over atoms σ_1, σ_2, σ_3.** -/
theorem jac_core3 (q s1 s2 s3 : R) :
    K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q))) (K.neg (K.mul (K.mul (K.add K.one q) (K.add K.one q)) s1))) (K.mul (K.add K.one q) s2)) (K.neg s3)) = K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q)))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1)))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1)))) (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg (K.add (K.add (K.mul s1 s1) (K.neg (K.mul (K.add K.one K.one) s2))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q)))))))))))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg (K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg (K.add (K.add (K.add (K.mul s1 (K.mul s1 s1)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul s1 s2)))) (K.mul (K.add (K.add K.one K.one) K.one) s3)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q s1))))))))))) (K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1)))) (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1)))) (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1)))))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1)))) (K.add (K.add (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1)))) (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg (K.add (K.add (K.mul s1 s1) (K.neg (K.mul (K.add K.one K.one) s2))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))))))))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul q (K.add (K.add K.one q) (K.neg (K.add (K.add K.one q) (K.neg s1))))))) := by
  lib_ring

/-- **6 #J(F_q) from N_1, N_2, N_3.** -/
theorem jac_from_counts3 (q : R) (p1 p2 p3 : R × R) :
    K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (FrobJacPair.prodA K q [p1, p2, p3]) = K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q)))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2, p3]))))))))))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 3)) (K.neg (FrobCurveN.sumS K q 3 [p1, p2, p3]))))))))) (K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add (K.mul (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3])))))) (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q))) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2, p3])))))))))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul q (K.add (K.add K.one q) (K.neg ((K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2, p3]))))))))) := by
  rw [FrobJacGenus3Sym.jac_sym3 K q p1 p2 p3, FrobJacGenus3Sym.n1_sym3 K q p1 p2 p3, FrobJacGenus3Sym.n2_sym3 K q p1 p2 p3,
    FrobJacGenus3N3.n3_sym3 K q p1 p2 p3]
  exact jac_core3 K q (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))

end

end FrobJacGenus3JacN

#print axioms FrobJacGenus3JacN.jac_core3
#print axioms FrobJacGenus3JacN.jac_from_counts3
