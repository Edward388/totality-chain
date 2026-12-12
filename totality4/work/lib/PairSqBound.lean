/-
  lib/PairSqBound.lean — T46 shared library: bounds for the pair-square sum (ordered ring, no sign conditions).

    rowSq_le_pairSq   rowSq a l ≤ pairSq (a :: l)
    pairSq_le         Σ_{i<j}(x_i − x_j)² ≤ n · p_2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Esym2Var

namespace LibPairSqBound
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem rowSq_le_pairSq (a : R) (l : List R) : O.le (rowSq K a l) (pairSq K (a :: l)) :=
  congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (rowSq K a l)) (LibEsym2Var.pairSq_nn K O l))

theorem pairSq_le (l : List R) : O.le (pairSq K l) (K.mul (castN K l.length) (psum K l 2)) := by
  rw [psum_var K l]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (LibPsumCS.sq_nn_ K O (psum K l 1)) (O.le_refl (pairSq K l)))

end LibPairSqBound

#print axioms LibPairSqBound.rowSq_le_pairSq
#print axioms LibPairSqBound.pairSq_le
