/-
  lib/SymBounds.lean — T46 shared library: chained bounds for symmetric sums of nonnegative numbers.

    e_le_pow    e_k ≤ e_1^k
    p_le_pow    p_k ≤ e_1^k   (k ≥ 1)
  (via e_k ≤ h_k ≤ e_1^k and p_k ≤ h_k.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHPow

namespace LibSymBounds
open DetChain LibRing LibNewton YMChain LibHDual LibHHIneq LibPsumHH LibHHPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem e_le_pow (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (esym K l k) (pw K (esym K l 1) k) :=
  O.le_trans _ _ _ (esym_le_hh K O l hx k) (hh_pow K O l hx k)

theorem p_le_pow (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (psum K l (k + 1)) (pw K (esym K l 1) (k + 1)) :=
  O.le_trans _ _ _ (psum_le_hh K O l hx k) (hh_pow K O l hx (k + 1))

end LibSymBounds

#print axioms LibSymBounds.e_le_pow
#print axioms LibSymBounds.p_le_pow
