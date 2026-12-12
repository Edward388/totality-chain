/-
  lib/PsumVarLe.lean — T46 shared library: p_1² ≤ n · p_2 over any ordered ring.

    psum2_nn     0 ≤ p_2
    psum_var_le  p_1² ≤ n · p_2      (no sign conditions on the entries)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Esym2Var

namespace LibPsumVarLe
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum2_nn : ∀ l : List R, O.le K.zero (psum K l 2)
  | [] => O.le_refl _
  | a :: l => by
    show O.le K.zero (K.add (K.mul (K.mul K.one a) a) (psum K l 2))
    exact congr_le K O (by lib_ring) (by lib_ring)
      (O.add_le_add _ _ _ _ (LibPsumCS.sq_nn_ K O a) (psum2_nn l))

theorem psum_var_le (l : List R) :
    O.le (K.mul (psum K l 1) (psum K l 1)) (K.mul (castN K l.length) (psum K l 2)) := by
  rw [psum_var K l]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (K.mul (psum K l 1) (psum K l 1))) (LibEsym2Var.pairSq_nn K O l))

end LibPsumVarLe

#print axioms LibPsumVarLe.psum2_nn
#print axioms LibPsumVarLe.psum_var_le
