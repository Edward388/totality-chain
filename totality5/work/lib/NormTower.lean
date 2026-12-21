/-
  lib/NormTower.lean — T46 shared library: the norm c · c^p ⋯ (lib/NormFp) in a tower:
    nrm_tower    N_(m+n)(c) = N_n(c) · N_m(c)^(p^n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceTower

namespace LibNormTower
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat)

/-- **N_(m+n)(c) = N_n(c) · N_m(c)^(p^n).** -/
theorem nrm_tower (c : R) (m : Nat) : ∀ n, nrmF K k c (m + n) = K.mul (nrmF K k c n) (pw K (nrmF K k c m) ((k + 1) ^ n))
  | 0 => by
    show nrmF K k c m = K.mul K.one (pw K (nrmF K k c m) 1)
    rw [LibPtFrobRoot.pw_one]; generalize nrmF K k c m = u; lib_ring
  | n + 1 => by
    show K.mul c (pw K (nrmF K k c (m + n)) (k + 1)) =
      K.mul (K.mul c (pw K (nrmF K k c n) (k + 1))) (pw K (nrmF K k c m) ((k + 1) ^ (n + 1)))
    rw [nrm_tower c m n, LibEuler.mul_pw_r, show (k + 1) ^ (n + 1) = (k + 1) ^ n * (k + 1) from rfl, LibEuler.pw_mul_r]
    generalize pw K (nrmF K k c n) (k + 1) = u; generalize pw K (pw K (nrmF K k c m) ((k + 1) ^ n)) (k + 1) = v; lib_ring

end LibNormTower

#print axioms LibNormTower.nrm_tower
