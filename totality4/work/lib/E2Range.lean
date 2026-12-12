/-
  lib/E2Range.lean — T46 shared library: a lower bound for e_2 from the range of the entries.

    e2_range   m ≤ x_i ≤ M:  p_1² + n m M ≤ 2 e_2 + (M + m) p_1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Popoviciu

namespace LibE2Range
open DetChain LibRing LibNewton YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem e2_range (m M : R) (l : List R) (h : ∀ x, List.Mem x l → O.le m x ∧ O.le x M) :
    O.le (K.add (K.mul (psum K l 1) (psum K l 1)) (K.mul (castN K l.length) (K.mul m M)))
      (K.add (K.add (esym K l 2) (esym K l 2)) (K.mul (K.add M m) (psum K l 1))) := by
  rw [LibEsym2Var.p1_sq K l]
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ (LibPopoviciu.pop_sum K O m M l h) (O.le_refl (K.add (esym K l 2) (esym K l 2))))

end LibE2Range

#print axioms LibE2Range.e2_range
