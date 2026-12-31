/-
  lang/FrobCount3 — LGL Shimura step E9 (genus 1: the count over F_(q^3)). For the Frobenius roots α, β of an elliptic
  curve over F_q (α + β = a, α β = q):
      α^3 + β^3 = a^3 − 3 q a                                                                      (ps3)
      N_3 = q^3 + 1 − (α^3 + β^3) = N_1 (q^2 + 1 + a^2 − q + a + q a),   N_1 = q + 1 − a             (count3)
  the factorisation x^3 + y^3 + z^3 − 3xyz = (x + y + z)(x^2 + y^2 + z^2 − xy − yz − zx) at (q, 1, −a); so
  #E(F_q) divides #E(F_(q^3)) with an explicit cofactor, as for F_(q^2) in lang/FrobDisc1.
    ps3, count3
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace FrobCount3

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **α^3 + β^3 = a^3 − 3qa.** -/
theorem ps3 (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.mul al (K.mul al al)) (K.mul be (K.mul be be)) = K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q a))) := by
  rw [← ha, ← hq]
  lib_ring

/-- **N_3 = N_1 (q^2 + 1 + a^2 − q + a + qa).** -/
theorem count3 (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.add (K.mul q (K.mul q q)) K.one) (K.neg (K.add (K.mul al (K.mul al al)) (K.mul be (K.mul be be))))
    = K.mul (K.add (K.add q K.one) (K.neg a))
        (K.add (K.add (K.add (K.add (K.add (K.mul q q) K.one) (K.mul a a)) (K.neg q)) a) (K.mul q a)) := by
  rw [ps3 K al be a q ha hq]
  lib_ring

end

end FrobCount3

#print axioms FrobCount3.ps3
#print axioms FrobCount3.count3
