/-
  lang/FrobCount6 — LGL Shimura step E9 (genus 1: the count over F_(q^6)). For the Frobenius roots α, β of an elliptic
  curve over F_q (α + β = a, α β = q), with s_3 = α^3 + β^3 = a^3 − 3qa (lang/FrobCount3):
      α^6 + β^6 = s_3^2 − 2 q^3                                                                    (ps6)
      N_6 = q^6 + 1 − (α^6 + β^6) = (q^3 + 1 − s_3)(q^3 + 1 + s_3) = N_3 · N_3'                     (count6)
  where N_3' is the count of the quadratic twist over F_(q^3); the same pattern as N_4 = N_2 N_2' in lang/FrobCount4.
    ps6, count6
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace FrobCount6

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **α^6 + β^6 = s_3^2 − 2q^3 with s_3 = a^3 − 3qa.** -/
theorem ps6 (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.mul (K.mul al (K.mul al al)) (K.mul al (K.mul al al))) (K.mul (K.mul be (K.mul be be)) (K.mul be (K.mul be be))) = K.add (K.mul (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q a)))) (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q a))))) (K.neg (K.add (K.mul q (K.mul q q)) (K.mul q (K.mul q q)))) := by
  rw [← ha, ← hq]
  lib_ring

/-- **N_6 = (q^3 + 1 − s_3)(q^3 + 1 + s_3).** -/
theorem count6 (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.add (K.mul (K.mul q (K.mul q q)) (K.mul q (K.mul q q))) K.one) (K.neg (K.add (K.mul (K.mul al (K.mul al al)) (K.mul al (K.mul al al))) (K.mul (K.mul be (K.mul be be)) (K.mul be (K.mul be be)))))
    = K.mul (K.add (K.add (K.mul q (K.mul q q)) K.one) (K.neg (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q a)))))) (K.add (K.add (K.mul q (K.mul q q)) K.one) (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul q a))))) := by
  rw [ps6 K al be a q ha hq]
  lib_ring

end

end FrobCount6

#print axioms FrobCount6.ps6
#print axioms FrobCount6.count6
