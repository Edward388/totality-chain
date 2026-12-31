/-
  lang/FrobDisc1 — LGL Shimura step E9 (genus 1: discriminant of Frobenius and the count over F_(q^2)). For the
  Frobenius roots α, β of an elliptic curve over F_q (α + β = a, α β = q):
      a^2 − 4q = (α − β)^2                                                                         (disc_sq)
  and with N_1 = q + 1 − a, N_2 = q^2 + 1 − (α^2 + β^2),
      N_2 = N_1 (2(q + 1) − N_1)                                                                   (count2)
  so #E(F_(q^2)) = #E(F_q) · #E'(F_q) for the quadratic twist E' (with N_1' = 2(q + 1) − N_1, lang/FrobTwist2).
    disc_sq, count2
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace FrobDisc1

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **a^2 − 4q = (α − β)^2.** -/
theorem disc_sq (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) q))
    = K.mul (K.add al (K.neg be)) (K.add al (K.neg be)) := by
  rw [← ha, ← hq]
  lib_ring

/-- **N_2 = N_1 (2(q + 1) − N_1).** -/
theorem count2 (al be q n1 n2 : R) (hq : K.mul al be = q)
    (h1 : n1 = K.add (K.add q K.one) (K.neg (K.add al be)))
    (h2 : n2 = K.add (K.add (K.mul q q) K.one) (K.neg (K.add (K.mul al al) (K.mul be be)))) :
    n2 = K.mul n1 (K.add (K.add (K.add q K.one) (K.add q K.one)) (K.neg n1)) := by
  rw [h2, h1, ← hq]
  lib_ring

end

end FrobDisc1

#print axioms FrobDisc1.disc_sq
#print axioms FrobDisc1.count2
