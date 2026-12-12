/-
  lib/BhatiaDavis.lean — T46 shared library: the Bhatia–Davis variance inequality.

    bhatia_davis   m ≤ x_i ≤ M:  Σ_{i<j}(x_i − x_j)² ≤ (n M − p_1)(p_1 − n m)
                   (n² Var ≤ (nM − Σx)(Σx − nm); implies Popoviciu)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Popoviciu
import lib.PairSqPerm

namespace LibBhatiaDavis
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem bhatia_davis (m M : R) (l : List R) (h : ∀ x, List.Mem x l → O.le m x ∧ O.le x M) :
    O.le (pairSq K l)
      (K.mul (K.add (K.mul (castN K l.length) M) (K.neg (psum K l 1)))
        (K.add (psum K l 1) (K.neg (K.mul (castN K l.length) m)))) := by
  have h1 := O.mul_le_mul_right _ _ _ (LibPopoviciu.pop_sum K O m M l h) (LibPsumPowMean.castN_nn K O l.length)
  rw [LibPairSqPerm.pairSq_eq K l]
  have h2 := O.add_le_add _ _ _ _ h1
    (O.le_refl (K.add (K.neg (K.mul (psum K l 1) (psum K l 1)))
      (K.neg (K.mul (K.mul (castN K l.length) (castN K l.length)) (K.mul m M)))))
  exact congr_le K O (by lib_ring) (by lib_ring) h2

end LibBhatiaDavis

#print axioms LibBhatiaDavis.bhatia_davis
