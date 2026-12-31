/-
  lang/FrobJacGenus3Zeta — LGL Shimura step E9 (genus 3): the zeta numerator through σ_1, σ_2, σ_3. For three root pairs
  with traces a_1, a_2, a_3 (lang/FrobJacFE.prodZ):
      P(T) = 1 − σ_1 T + (3q + σ_2) T^2 − (σ_3 + 2 q σ_1) T^3 + (3 q^2 + q σ_2) T^4 − q^2 σ_1 T^5 + q^3 T^6     (zeta_sym3)
  (palindromic up to the powers of q, as the functional equation lang/FrobJacFE.fe requires).
    zeta_sym3
  Lean 4 core plus lang/FrobJacFE; proofs by lib_ring, no axioms.
-/
import lang.FrobJacFE

namespace FrobJacGenus3Zeta

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **The genus-3 zeta numerator through σ_1, σ_2, σ_3.** -/
theorem zeta_sym3 (q T : R) (p1 p2 p3 : R × R) :
    FrobJacFE.prodZ K q T [p1, p2, p3] = K.add (K.add (K.add (K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) T)))
        (K.mul (K.add (K.mul (K.add (K.add K.one K.one) K.one) q) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))) (K.mul T T)))
        (K.neg (K.mul (K.add (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.mul (K.add K.one K.one) (K.mul q (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))))) (K.mul T (K.mul T T)))))
        (K.mul (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q q)) (K.mul q (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))) (K.mul T (K.mul T (K.mul T T)))))
        (K.neg (K.mul (K.mul (K.mul q q) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.mul T (K.mul T (K.mul T (K.mul T T)))))))
        (K.mul (K.mul q (K.mul q q)) (K.mul T (K.mul T (K.mul T (K.mul T (K.mul T T)))))) := by
  show K.mul (K.add (K.add K.one (K.neg (K.mul (K.add p1.1 p1.2) T))) (K.mul q (K.mul T T))) (K.mul (K.add (K.add K.one (K.neg (K.mul (K.add p2.1 p2.2) T))) (K.mul q (K.mul T T))) (K.mul (K.add (K.add K.one (K.neg (K.mul (K.add p3.1 p3.2) T))) (K.mul q (K.mul T T))) K.one)) = K.add (K.add (K.add (K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) T)))
        (K.mul (K.add (K.mul (K.add (K.add K.one K.one) K.one) q) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2)))) (K.mul T T)))
        (K.neg (K.mul (K.add (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) (K.mul (K.add K.one K.one) (K.mul q (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))))) (K.mul T (K.mul T T)))))
        (K.mul (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q q)) (K.mul q (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))) (K.mul T (K.mul T (K.mul T T)))))
        (K.neg (K.mul (K.mul (K.mul q q) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) (K.mul T (K.mul T (K.mul T (K.mul T T)))))))
        (K.mul (K.mul q (K.mul q q)) (K.mul T (K.mul T (K.mul T (K.mul T (K.mul T T))))))
  lib_ring

end

end FrobJacGenus3Zeta

#print axioms FrobJacGenus3Zeta.zeta_sym3
