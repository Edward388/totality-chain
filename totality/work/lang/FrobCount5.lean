/-
  lang/FrobCount5 — LGL Shimura step E9 (genus 1: the count over F_(q^5)). For the Frobenius roots α, β of an elliptic
  curve over F_q (α + β = a, α β = q), with c = q + 1 and m = c^2 − 5q:
      α^5 + β^5 = a^5 − 5 q a^3 + 5 q^2 a                                                          (ps5)
      N_5 = q^5 + 1 − (α^5 + β^5) = N_1 (a^4 + c a^3 + m a^2 + c m a + 5 q^2 + c^2 m),   N_1 = c − a   (count5)
  so #E(F_q) divides #E(F_(q^5)) with an explicit cofactor, as for the quadratic, cubic and quartic extensions in
  lang/FrobDisc1, lang/FrobCount3, lang/FrobCount4.
    ps5, count5
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace FrobCount5

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **α^5 + β^5 = a^5 − 5qa^3 + 5q^2a.** -/
theorem ps5 (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.mul al (K.mul (K.mul al al) (K.mul al al))) (K.mul be (K.mul (K.mul be be) (K.mul be be))) = (K.add (K.add (K.mul a (K.mul (K.mul a a) (K.mul a a))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul q (K.mul a (K.mul a a)))))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul q q) a))) := by
  rw [← ha, ← hq]
  lib_ring

/-- **N_5 = N_1 (a^4 + c a^3 + m a^2 + c m a + 5q^2 + c^2 m).** -/
theorem count5 (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.add (K.mul q (K.mul (K.mul q q) (K.mul q q))) K.one) (K.neg (K.add (K.mul al (K.mul (K.mul al al) (K.mul al al))) (K.mul be (K.mul (K.mul be be) (K.mul be be)))))
    = K.mul (K.add (K.add q K.one) (K.neg a))
        (K.add (K.add (K.add (K.add (K.mul (K.mul a a) (K.mul a a)) (K.mul (K.add q K.one) (K.mul a (K.mul a a))))
          (K.mul (K.add (K.mul (K.add q K.one) (K.add q K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) q))) (K.mul a a))) (K.mul (K.mul (K.add q K.one) (K.add (K.mul (K.add q K.one) (K.add q K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) q)))) a))
          (K.add (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul q q)) (K.mul (K.mul (K.add q K.one) (K.add q K.one)) (K.add (K.mul (K.add q K.one) (K.add q K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) q)))))) := by
  rw [ps5 K al be a q ha hq]
  lib_ring

end

end FrobCount5

#print axioms FrobCount5.ps5
#print axioms FrobCount5.count5
