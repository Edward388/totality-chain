/-
  lib/HHPow.lean — T46 shared library: h_k ≤ e_1^k for nonnegative entries.

    hh_one     h_1 = e_1
    hh_pow     x_i ≥ 0 ⇒ h_k ≤ e_1^k                 (from HHProd: h_{k+1} ≤ h_k h_1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHProd
import lib.PsumHH

namespace LibHHPow
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibHHProd LibEsymTP2

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hh_one : ∀ l : List R, hh K l 1 = esym K l 1
  | [] => rfl
  | c :: l => by
    show K.add (hh K l 1) (K.mul c (hstep K c (hh K l) 0)) = K.add (esym K l 1) (K.mul c (esym K l 0))
    rw [hh_one l, show hstep K c (hh K l) 0 = hh K l 0 from rfl, hh_zero, LibEsymRev.esym_zero]

theorem hh_pow (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) : ∀ k, O.le (hh K l k) (pw K (esym K l 1) k)
  | 0 => by rw [hh_zero]; exact O.le_refl _
  | k + 1 => by
    have h1 := hh_prod K O l hx k 1
    have ih := hh_pow l hx k
    have he : O.le K.zero (esym K l 1) := by rw [← hh_one]; exact hh_nn K O l hx 1
    have h2 := O.mul_le_mul_right _ _ (hh K l 1) ih (hh_nn K O l hx 1)
    rw [hh_one] at h1 h2
    exact O.le_trans _ _ _ h1 h2

end LibHHPow

#print axioms LibHHPow.hh_pow

#print axioms LibHHPow.hh_one
