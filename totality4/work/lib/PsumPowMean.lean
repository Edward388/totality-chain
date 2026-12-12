/-
  lib/PsumPowMean.lean — T46 shared library: power-mean inequality for power sums.

    castN_nn       0 ≤ n (as a ring element)
    psum_powmean   x_i ≥ 0:  p_1^(k+1) ≤ n^k · p_(k+1)     (n = length)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumCheb

namespace LibPsumPowMean
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibPsumBasic LibPsumCheb

variable {R : Type} (K : CRing R) (O : ORing K)

theorem castN_nn : ∀ n : Nat, O.le K.zero (castN K n)
  | 0 => O.le_refl _
  | n + 1 => by
    show O.le K.zero (K.add K.one (castN K n))
    exact congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (LibLCHeat.zero_le_one K O) (castN_nn n))

theorem psum_powmean (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) : ∀ k : Nat,
    O.le (pw K (psum K l 1) (k + 1)) (K.mul (pw K (castN K l.length) k) (psum K l (k + 1)))
  | 0 => by
    show O.le (K.mul K.one (psum K l 1)) (K.mul K.one (psum K l 1))
    exact O.le_refl _
  | k + 1 => by
    have hp1 := psum_nn K O 1 l hx
    have hn := pw_nonneg K O _ (castN_nn K O l.length) k
    have h1 := O.mul_le_mul_right _ _ _ (psum_powmean l hx k) hp1
    have h2 := O.mul_le_mul_right _ _ _ (psum_cheb K O (k + 1) 1 l hx) hn
    show O.le (K.mul (pw K (psum K l 1) (k + 1)) (psum K l 1))
      (K.mul (K.mul (pw K (castN K l.length) k) (castN K l.length)) (psum K l (k + 1 + 1)))
    exact O.le_trans _ _ _ h1 (congr_le K O (by lib_ring) (by lib_ring) h2)

end LibPsumPowMean

#print axioms LibPsumPowMean.castN_nn
#print axioms LibPsumPowMean.psum_powmean
