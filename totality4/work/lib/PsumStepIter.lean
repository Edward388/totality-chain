/-
  lib/PsumStepIter.lean — T46 shared library: several steps in the exponent of a power sum.

    psum_iter_le   0 ≤ M, 0 ≤ x_i ≤ M:   p_(k+j) ≤ M^j p_k
    psum_iter_ge   0 ≤ m ≤ x_i:          m^j p_k ≤ p_(k+j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumStep

namespace LibPsumStepIter
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibPsumStep

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_iter_le (M : R) (hM : O.le K.zero M) (l : List R) (h : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M)
    (k : Nat) : ∀ j, O.le (psum K l (k + j)) (K.mul (pw K M j) (psum K l k))
  | 0 => congr_le K O rfl (show psum K l k = K.mul K.one (psum K l k) by lib_ring) (O.le_refl _)
  | j + 1 => by
    have s1 := psum_step_le K O M (k + j) l h
    have s2 := O.mul_le_mul_right _ _ _ (psum_iter_le M hM l h k j) hM
    have a2 : O.le (K.mul M (psum K l (k + j))) (K.mul (K.mul (pw K M j) M) (psum K l k)) :=
      congr_le K O (by lib_ring) (by lib_ring) s2
    exact O.le_trans _ _ _ s1 a2

theorem psum_iter_ge (m : R) (hm : O.le K.zero m) (l : List R) (h : ∀ x, List.Mem x l → O.le m x)
    (k : Nat) : ∀ j, O.le (K.mul (pw K m j) (psum K l k)) (psum K l (k + j))
  | 0 => congr_le K O (show psum K l k = K.mul K.one (psum K l k) by lib_ring) rfl (O.le_refl _)
  | j + 1 => by
    have s1 := psum_step_ge K O m hm (k + j) l h
    have s2 := O.mul_le_mul_right _ _ _ (psum_iter_ge m hm l h k j) hm
    have a1 : O.le (K.mul (K.mul (pw K m j) m) (psum K l k)) (K.mul m (psum K l (k + j))) :=
      congr_le K O (by lib_ring) (by lib_ring) s2
    exact O.le_trans _ _ _ a1 s1

end LibPsumStepIter

#print axioms LibPsumStepIter.psum_iter_le
#print axioms LibPsumStepIter.psum_iter_ge
