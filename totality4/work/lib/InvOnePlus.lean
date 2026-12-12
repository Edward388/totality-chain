/-
  lib/InvOnePlus.lean — T46 shared library (G946): inverse of 1 + a via the inverse of 1 − a² (any commutative ring).

    inv_one_plus   (1 − a²)·v = 1 ⇒ (1 + a)·((1 − a)·v) = 1
  In the truncated ring with a = q^m, v = 1/(1 − q^{2m}) has positive coefficients (TPPosInv); writes the inverse of the θ factor (1 + q^{2n+1}c)
  in the form "(1 − a) × positive series" (for agent3's ratio inequality). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac

namespace LibInvOnePlus
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem inv_one_plus (a v : R) (h : K.mul (K.add K.one (K.neg (K.mul a a))) v = K.one) :
    K.mul (K.add K.one a) (K.mul (K.add K.one (K.neg a)) v) = K.one := by
  have e : K.mul (K.add K.one a) (K.mul (K.add K.one (K.neg a)) v) = K.mul (K.add K.one (K.neg (K.mul a a))) v := by lib_ring
  rw [e, h]

end LibInvOnePlus

#print axioms LibInvOnePlus.inv_one_plus
