/-
  lib/H90Unit.lean — T46 shared library: Hilbert 90 in the form z = b / σ(b) (characteristic p, σ(c) = c^p):
    h90_unit   z · b^p = b and b t = 1 ⇒ z = b · t^p
    h90_conv   no zero divisors, b t = 1, b^(p^e) = b, z = b · t^p ⇒ N_e(z) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.H90Witness

namespace LibH90Unit
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat)

theorem h90_unit (z b t : R) (hz : K.mul z (pw K b (k + 1)) = b) (ht : K.mul b t = K.one) :
    z = K.mul b (pw K t (k + 1)) := by
  have h1 : K.mul (pw K b (k + 1)) (pw K t (k + 1)) = K.one := by
    rw [← LibEuler.mul_pw_r, ht, LibNegOneSq.pw_one_n]
  calc z = K.mul z (K.mul (pw K b (k + 1)) (pw K t (k + 1))) := by rw [h1]; lib_ring
    _ = K.mul (K.mul z (pw K b (k + 1))) (pw K t (k + 1)) := by
        generalize pw K b (k + 1) = u; generalize pw K t (k + 1) = v; lib_ring
    _ = K.mul b (pw K t (k + 1)) := by rw [hz]

theorem nrm_one : ∀ e, nrmF K k K.one e = K.one := fun e => by
  rw [LibNormFixedFp.nrm_fixed_elt K k K.one (LibNegOneSq.pw_one_n K _) e, LibNegOneSq.pw_one_n]

/-- **z = b / σ(b) with b ∈ F_(p^e) has norm 1.** -/
theorem h90_conv (hK : NoZD K) (z b t : R) (e : Nat) (ht : K.mul b t = K.one) (hb : pw K b ((k + 1) ^ e) = b)
    (hz : z = K.mul b (pw K t (k + 1))) : nrmF K k z e = K.one := by
  have htf : pw K t ((k + 1) ^ e) = t := LibFixPowInv.fix_inv K _ b t hb ht
  rw [hz, nrm_mul, LibNormFrobInv.nrm_frob_inv K k hK t e htf, ← nrm_mul, ht, nrm_one]

end LibH90Unit

#print axioms LibH90Unit.h90_unit
#print axioms LibH90Unit.nrm_one
#print axioms LibH90Unit.h90_conv
