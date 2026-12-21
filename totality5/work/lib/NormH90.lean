/-
  lib/NormH90.lean — T46 shared library: the easy half of multiplicative Hilbert 90 for the Frobenius:
    nrm_h90   no zero divisors, c ≠ 0, c^(p^e) = c, d · c = c^p ⇒ N_e(d) = 1     (d = c^(p−1) = σ(c)/c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormIter

namespace LibNormH90
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat)

/-- **N_e(σ(c)/c) = 1.** -/
theorem nrm_h90 (hK : NoZD K) (h10 : K.one ≠ K.zero) (c d : R) (hc0 : c ≠ K.zero) (e : Nat)
    (h : pw K c ((k + 1) ^ e) = c) (hd : K.mul d c = pw K c (k + 1)) : nrmF K k d e = K.one := by
  have h1 : K.mul (nrmF K k d e) (nrmF K k c e) = K.mul K.one (nrmF K k c e) := by
    rw [← nrm_mul K k d c e, hd, LibNormFrobInv.nrm_frob_inv K k hK c e h]; generalize nrmF K k c e = u; lib_ring
  have hN : nrmF K k c e ≠ K.zero := fun h0 => hc0 (LibNormNonzero.nrm_eq_zero K k hK h10 c e h0)
  exact LibFermatRing.cancel_r K hK _ _ _ hN h1

end LibNormH90

#print axioms LibNormH90.nrm_h90
