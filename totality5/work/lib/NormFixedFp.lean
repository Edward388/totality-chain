/-
  lib/NormFixedFp.lean — T46 shared library: the norm (lib/NormFp) of a Frobenius-fixed element:
    nrm_fixed_elt   s^p = s ⇒ N_e(s) = s^e
    nrm_fixed_mul   s^p = s ⇒ N_e(s a) = s^e · N_e(a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceFixedFp

namespace LibNormFixedFp
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat)

theorem pw_comm (a : R) (m n : Nat) : pw K (pw K a m) n = pw K (pw K a n) m := by
  rw [← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r, Nat.mul_comm]

/-- **s^p = s ⇒ N_e(s) = s^e.** -/
theorem nrm_fixed_elt (s : R) (hs : pw K s (k + 1) = s) : ∀ e, nrmF K k s e = pw K s e
  | 0 => rfl
  | e + 1 => by
    show K.mul s (pw K (nrmF K k s e) (k + 1)) = K.mul (pw K s e) s
    rw [nrm_fixed_elt s hs e, pw_comm K s e (k + 1), hs]
    generalize pw K s e = u; lib_ring

theorem nrm_fixed_mul (s : R) (hs : pw K s (k + 1) = s) (a : R) (e : Nat) :
    nrmF K k (K.mul s a) e = K.mul (pw K s e) (nrmF K k a e) := by
  rw [nrm_mul K k s a e, nrm_fixed_elt K k s hs e]

end LibNormFixedFp

#print axioms LibNormFixedFp.pw_comm
#print axioms LibNormFixedFp.nrm_fixed_elt
#print axioms LibNormFixedFp.nrm_fixed_mul
