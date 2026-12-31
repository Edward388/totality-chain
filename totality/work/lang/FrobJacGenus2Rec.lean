/-
  lang/FrobJacGenus2Rec — LGL Shimura step E9 (genus 2): the point counts N_1, N_2 of the curve recover the symmetric
  functions of the traces. With σ_1 = a_1 + a_2, σ_2 = a_1 a_2 (lang/FrobJacGenus2Sym) and
  N_n = 1 + q^n − Σ s_n(a_i, q) (lang/FrobCurveN):
      σ_1 = 1 + q − N_1                                                                             (sigma1_rec)
      2 σ_2 = N_2 − (1 + q^2 + 4 q) + σ_1^2                                                         (sigma2_rec)
  so (when 2 is invertible) N_1 and N_2 determine P(T) and every N_n of a genus-2 curve, without division in the
  statement.
    sigma1_rec, sigma2_rec
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN

namespace FrobJacGenus2Rec

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **σ_1 = 1 + q − N_1.** -/
theorem sigma1_rec (q : R) (p1 p2 : R × R) :
    K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)
    = K.add (K.add K.one q)
        (K.neg (K.add (K.add K.one (FrobTrace2.powR K q 1)) (K.neg (FrobCurveN.sumS K q 1 [p1, p2])))) := by
  show K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)
    = K.add (K.add K.one q)
        (K.neg (K.add (K.add K.one (K.mul q K.one)) (K.neg (K.add (K.add p1.1 p1.2) (K.add (K.add p2.1 p2.2) K.zero)))))
  lib_ring

/-- **2 σ_2 = N_2 − (1 + q^2 + 4 q) + σ_1^2.** -/
theorem sigma2_rec (q : R) (p1 p2 : R × R) :
    K.mul (K.add K.one K.one) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))
    = K.add (K.add (K.add (K.add K.one (FrobTrace2.powR K q 2)) (K.neg (FrobCurveN.sumS K q 2 [p1, p2])))
        (K.neg (K.add (K.add K.one (K.mul q q)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) q))))
        (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))) := by
  show K.mul (K.add K.one K.one) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))
    = K.add (K.add (K.add (K.add K.one (K.mul q (K.mul q K.one)))
          (K.neg (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p1.1 p1.2)) (K.neg (K.mul q (K.add K.one K.one))))
            (K.add (K.add (K.mul (K.add p2.1 p2.2) (K.add p2.1 p2.2)) (K.neg (K.mul q (K.add K.one K.one)))) K.zero))))
        (K.neg (K.add (K.add K.one (K.mul q q)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) q))))
        (K.mul (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))
  lib_ring

end

end FrobJacGenus2Rec

#print axioms FrobJacGenus2Rec.sigma1_rec
#print axioms FrobJacGenus2Rec.sigma2_rec
