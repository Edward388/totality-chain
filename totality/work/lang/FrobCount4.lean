/-
  lang/FrobCount4 — LGL Shimura step E9 (genus 1: the count over F_(q^4)). For the Frobenius roots α, β of an elliptic
  curve over F_q (α + β = a, α β = q), with s_2 = α^2 + β^2 = a^2 − 2q:
      α^4 + β^4 = s_2^2 − 2 q^2                                                                    (ps4)
      N_4 = q^4 + 1 − (α^4 + β^4) = (q^2 + 1 − s_2)(q^2 + 1 + s_2) = N_2 · N_2'                     (count4)
  where N_2 = q^2 + 1 − s_2 is the count over F_(q^2) and N_2' that of the quadratic twist over F_(q^2); with
  lang/FrobDisc1 (N_2 = N_1 N_1') this gives N_4 = N_1 N_1' N_2'.
    ps4, count4
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace FrobCount4

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **α^4 + β^4 = s_2^2 − 2q^2 with s_2 = a^2 − 2q.** -/
theorem ps4 (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.mul (K.mul al al) (K.mul al al)) (K.mul (K.mul be be) (K.mul be be)) = K.add (K.mul (K.add (K.mul a a) (K.neg (K.add q q))) (K.add (K.mul a a) (K.neg (K.add q q)))) (K.neg (K.add (K.mul q q) (K.mul q q))) := by
  rw [← ha, ← hq]
  lib_ring

/-- **N_4 = (q^2 + 1 − s_2)(q^2 + 1 + s_2).** -/
theorem count4 (al be a q : R) (ha : K.add al be = a) (hq : K.mul al be = q) :
    K.add (K.add (K.mul (K.mul q q) (K.mul q q)) K.one) (K.neg (K.add (K.mul (K.mul al al) (K.mul al al)) (K.mul (K.mul be be) (K.mul be be))))
    = K.mul (K.add (K.add (K.mul q q) K.one) (K.neg (K.add (K.mul a a) (K.neg (K.add q q))))) (K.add (K.add (K.mul q q) K.one) (K.add (K.mul a a) (K.neg (K.add q q)))) := by
  rw [ps4 K al be a q ha hq]
  lib_ring

end

end FrobCount4

#print axioms FrobCount4.ps4
#print axioms FrobCount4.count4
