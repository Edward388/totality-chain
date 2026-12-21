/-
  lib/NormNonzero.lean — T46 shared library: without zero divisors the norm c · c^p ⋯ c^(p^(e−1)) vanishes only
  at 0.
    nrm_eq_zero    N_e(c) = 0 ⇒ c = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceLinFp

namespace LibNormNonzero
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat)

theorem nrm_eq_zero (hK : NoZD K) (h10 : K.one ≠ K.zero) (c : R) : ∀ e, nrmF K k c e = K.zero → c = K.zero
  | 0, h => absurd h h10
  | e + 1, h => match hK _ _ h with
    | Or.inl h1 => h1
    | Or.inr h2 => nrm_eq_zero hK h10 c e (LibPtFrobInj.pw_eq_zero K hK _ k h2)

end LibNormNonzero

#print axioms LibNormNonzero.nrm_eq_zero
