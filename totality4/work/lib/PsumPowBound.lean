/-
  lib/PsumPowBound.lean — T46 shared library: two-sided bounds of p_(k+1) by p_1.

    psum_le_p1pow   x_i ≥ 0:  p_(k+1) ≤ p_1^(k+1)
    psum_bounds     x_i ≥ 0:  p_1^(k+1) ≤ n^k p_(k+1)  and  p_(k+1) ≤ p_1^(k+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumPowMean
import lib.PsumSuper

namespace LibPsumPowBound
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumBasic

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_le_p1pow (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) : ∀ k : Nat,
    O.le (psum K l (k + 1)) (pw K (psum K l 1) (k + 1))
  | 0 => congr_le K O rfl (show psum K l 1 = K.mul K.one (psum K l 1) by lib_ring) (O.le_refl _)
  | k + 1 => by
    have h1 := LibPsumSuper.psum_super K O (k + 1) 1 l hx
    have h2 := O.mul_le_mul_right _ _ _ (psum_le_p1pow l hx k) (psum_nn K O 1 l hx)
    exact O.le_trans _ _ _ h1 h2

theorem psum_bounds (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (pw K (psum K l 1) (k + 1)) (K.mul (pw K (castN K l.length) k) (psum K l (k + 1))) ∧
    O.le (psum K l (k + 1)) (pw K (psum K l 1) (k + 1)) :=
  ⟨LibPsumPowMean.psum_powmean K O l hx k, psum_le_p1pow K O l hx k⟩

end LibPsumPowBound

#print axioms LibPsumPowBound.psum_le_p1pow
#print axioms LibPsumPowBound.psum_bounds
