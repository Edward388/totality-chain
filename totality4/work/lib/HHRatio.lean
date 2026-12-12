/-
  lib/HHRatio.lean — T46 shared library: iterating h_1 h_k ≤ (k+1) h_(k+1).

    rf k j       rising product (k+1)(k+2)…(k+j) in the ring
    hh_ratio     x_i ≥ 0:  h_1^j · h_k ≤ (k+1)…(k+j) · h_(k+j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHE1
import lib.PsumPowMean

namespace LibHHRatio
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq

variable {R : Type} (K : CRing R) (O : ORing K)

def rf (k : Nat) : Nat → R
  | 0 => K.one
  | j + 1 => K.mul (rf k j) (castN K (k + j + 1))

theorem rf_nn (k : Nat) : ∀ j, O.le K.zero (rf K k j)
  | 0 => LibLCHeat.zero_le_one K O
  | j + 1 => O.mul_nonneg _ _ (rf_nn k j) (LibPsumPowMean.castN_nn K O _)

theorem hh_ratio (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) : ∀ j,
    O.le (K.mul (pw K (hh K l 1) j) (hh K l k)) (K.mul (rf K k j) (hh K l (k + j)))
  | 0 => by
    show O.le (K.mul K.one (hh K l k)) (K.mul K.one (hh K l k))
    exact O.le_refl _
  | j + 1 => by
    have h1n := hh_nn K O l hx 1
    have ih := O.mul_le_mul_right _ _ _ (hh_ratio l hx k j) h1n
    have h2 := O.mul_le_mul_right _ _ _ (LibHHE1.hh_e1 K O l hx (k + j)) (rf_nn K O k j)
    show O.le (K.mul (K.mul (pw K (hh K l 1) j) (hh K l 1)) (hh K l k))
      (K.mul (K.mul (rf K k j) (castN K (k + j + 1))) (hh K l (k + j + 1)))
    exact O.le_trans _ _ _ (congr_le K O (by lib_ring) rfl ih) (congr_le K O (by lib_ring) (by lib_ring) h2)

end LibHHRatio

#print axioms LibHHRatio.rf_nn
#print axioms LibHHRatio.hh_ratio
