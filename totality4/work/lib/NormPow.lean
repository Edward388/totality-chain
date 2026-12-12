/-
  lib/NormPow.lean — T46 shared library: the norm (lib/NormFp) is a power (any commutative ring):
    geomS e      1 + p + … + p^(e−1)     (geomS (e+1) = 1 + p · geomS e)
    nrm_pow      N_e(z) = z^(geomS e)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormOnePow

namespace LibNormPow
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat)

/-- 1 + p + … + p^(e−1). -/
def geomS : Nat → Nat
  | 0 => 0
  | e + 1 => 1 + (k + 1) * geomS e

theorem nrm_pow (z : R) : ∀ e, nrmF K k z e = pw K z (geomS k e)
  | 0 => rfl
  | e + 1 => by
    show K.mul z (pw K (nrmF K k z e) (k + 1)) = pw K z (1 + (k + 1) * geomS k e)
    rw [nrm_pow z e, ← LibEuler.pw_mul_r, LibEuler.pw_add_r, LibPtFrobRoot.pw_one, Nat.mul_comm]

end LibNormPow

#print axioms LibNormPow.nrm_pow
