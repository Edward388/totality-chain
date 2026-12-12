/-
  lib/PsumUnitIter.lean — T46 shared library: power sums monotone in the exponent, several steps.

    psum_unit_iter_le   0 ≤ x_i ≤ 1:  p_(k+j) ≤ p_k
    psum_unit_iter_ge   1 ≤ x_i:      p_k ≤ p_(k+j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumUnit

namespace LibPsumUnitIter
open DetChain LibRing LibNewton YMChain LibPsumUnit

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_unit_iter_le (l : List R) (h : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) (k : Nat) :
    ∀ j, O.le (psum K l (k + j)) (psum K l k)
  | 0 => O.le_refl _
  | j + 1 => O.le_trans _ _ _ (psum_succ_le K O (k + j) l h) (psum_unit_iter_le l h k j)

theorem psum_unit_iter_ge (l : List R) (h : ∀ x, List.Mem x l → O.le K.one x) (k : Nat) :
    ∀ j, O.le (psum K l k) (psum K l (k + j))
  | 0 => O.le_refl _
  | j + 1 => O.le_trans _ _ _ (psum_unit_iter_ge l h k j) (psum_succ_ge K O (k + j) l h)

end LibPsumUnitIter

#print axioms LibPsumUnitIter.psum_unit_iter_le
#print axioms LibPsumUnitIter.psum_unit_iter_ge
