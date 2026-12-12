/-
  lib/NormIter.lean — T46 shared library: the norm (lib/NormFp) over a multiple of the period:
    nrm_iter   no zero divisors, c^(p^e) = c ⇒ N_(e·m)(c) = N_e(c)^m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceIter

namespace LibNormIter
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat)

/-- **c^(p^e) = c ⇒ N_(e·m)(c) = N_e(c)^m.** -/
theorem nrm_iter (hK : NoZD K) (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) :
    ∀ m, nrmF K k c (e * m) = pw K (nrmF K k c e) m
  | 0 => rfl
  | m + 1 => by
    show nrmF K k c (e * m + e) = K.mul (pw K (nrmF K k c e) m) (nrmF K k c e)
    have hN := nrm_fixed K k hK c e h
    have hx : pw K (pw K (nrmF K k c e) m) (k + 1) = pw K (nrmF K k c e) m := by
      rw [LibNormFixedFp.pw_comm, hN]
    rw [LibNormTower.nrm_tower K k c (e * m) e, nrm_iter hK c e h m, LibFrobOrbit.fix_iter K (k + 1) _ hx e]
    generalize pw K (nrmF K k c e) m = u; generalize nrmF K k c e = v; lib_ring

end LibNormIter

#print axioms LibNormIter.nrm_iter
