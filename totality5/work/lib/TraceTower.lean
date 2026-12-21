/-
  lib/TraceTower.lean — T46 shared library: the trace in a tower, in characteristic p:
    trc_tower    Tr_(m+n)(c) = Tr_n(c) + Tr_m(c)^(p^n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormNonzero

namespace LibTraceTower
open DetChain LibRing LibASFrob

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Tr_(m+n)(c) = Tr_n(c) + Tr_m(c)^(p^n).** -/
theorem trc_tower (c : R) (m : Nat) : ∀ n, trc K k c (m + n) = K.add (trc K k c n) (pw K (trc K k c m) ((k + 1) ^ n))
  | 0 => by
    show trc K k c m = K.add K.zero (pw K (trc K k c m) 1)
    rw [LibPtFrobRoot.pw_one]; generalize trc K k c m = u; lib_ring
  | n + 1 => by
    show K.add c (pw K (trc K k c (m + n)) (k + 1)) =
      K.add (K.add c (pw K (trc K k c n) (k + 1))) (pw K (trc K k c m) ((k + 1) ^ (n + 1)))
    rw [trc_tower c m n, LibFrob.frob_add K k hp hc, show (k + 1) ^ (n + 1) = (k + 1) ^ n * (k + 1) from rfl,
      LibEuler.pw_mul_r]
    generalize pw K (trc K k c n) (k + 1) = u; generalize pw K (pw K (trc K k c m) ((k + 1) ^ n)) (k + 1) = v; lib_ring

end LibTraceTower

#print axioms LibTraceTower.trc_tower
