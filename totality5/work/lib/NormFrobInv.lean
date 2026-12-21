/-
  lib/NormFrobInv.lean — T46 shared library: the norm (lib/NormFp) and the Frobenius:
    nrm_frob       N_e(c)^p = N_e(c^p)
    nrm_frob_inv   no zero divisors, c^(p^e) = c ⇒ N_e(c^p) = N_e(c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceFrobInv

namespace LibNormFrobInv
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat)

theorem nrm_frob (c : R) : ∀ e, pw K (nrmF K k c e) (k + 1) = nrmF K k (pw K c (k + 1)) e
  | 0 => LibNegOneSq.pw_one_n K (k + 1)
  | e + 1 => by
    show pw K (K.mul c (pw K (nrmF K k c e) (k + 1))) (k + 1) =
      K.mul (pw K c (k + 1)) (pw K (nrmF K k (pw K c (k + 1)) e) (k + 1))
    rw [LibEuler.mul_pw_r, nrm_frob c e]

theorem nrm_frob_inv (hK : NoZD K) (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) :
    nrmF K k (pw K c (k + 1)) e = nrmF K k c e := by
  rw [← nrm_frob K k c e]; exact nrm_fixed K k hK c e h

end LibNormFrobInv

#print axioms LibNormFrobInv.nrm_frob
#print axioms LibNormFrobInv.nrm_frob_inv
