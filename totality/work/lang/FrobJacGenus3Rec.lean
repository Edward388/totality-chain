/-
  lang/FrobJacGenus3Rec — LGL Shimura step E9 (genus 3): the counts N_1, N_2, N_3 of the curve recover σ_2 and σ_3.
  With σ_1 = a_1 + a_2 + a_3 = 1 + q − N_1 (lang/FrobJacGenus3Sym):
      2 σ_2 = σ_1^2 − 6 q − (1 + q^2 − N_2)                                                        (sigma2_rec3)
      3 σ_3 = (1 + q^3 − N_3) − σ_1^3 + 3 σ_1 σ_2 + 3 q σ_1                                        (sigma3_rec3)
  so (when 2 and 3 are invertible) N_1, N_2, N_3 determine the zeta function of a genus-3 curve
  (lang/FrobJacGenus3Zeta), stated without division.
    sigma2_rec3, sigma3_rec3
  Lean 4 core plus lang/FrobJacGenus3Sym, lang/FrobJacGenus3N3; proofs by rewriting and lib_ring, no axioms.
-/
import lang.FrobJacGenus3Sym
import lang.FrobJacGenus3N3

namespace FrobJacGenus3Rec

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **2 σ_2 = σ_1^2 − 6 q − (1 + q^2 − N_2).** -/
theorem sigma2_rec3 (q : R) (p1 p2 p3 : R × R) :
    K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))
    = K.add (K.add (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) q)))
        (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg (K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2, p3])))))) := by
  rw [FrobJacGenus3Sym.n2_sym3 K q p1 p2 p3]
  lib_ring

/-- **3 σ_3 = (1 + q^3 − N_3) − σ_1^3 + 3 σ_1 σ_2 + 3 q σ_1.** -/
theorem sigma3_rec3 (q : R) (p1 p2 p3 : R × R) :
    K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))
    = K.add (K.add (K.add (K.add (K.add K.one (K.mul q (K.mul q q))) (K.neg (K.add (K.add K.one (FrobTrace2.powR K q 3)) (K.neg (FrobCurveN.sumS K q 3 [p1, p2, p3])))))
        (K.neg (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))))
        (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) := by
  rw [FrobJacGenus3N3.n3_sym3 K q p1 p2 p3]
  lib_ring

end

end FrobJacGenus3Rec

#print axioms FrobJacGenus3Rec.sigma2_rec3
#print axioms FrobJacGenus3Rec.sigma3_rec3
