/-
  lib/H2Upper.lean — T46 shared library: h_2 and 2e_2 are at most p_1² for nonnegative entries.

    two_e2_le   x_i ≥ 0:  2 e_2 ≤ p_1²
    hh2_le      x_i ≥ 0:  h_2 ≤ p_1²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.H2E2

namespace LibH2Upper
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual

variable {R : Type} (K : CRing R) (O : ORing K)

theorem two_e2_le (l : List R) :
    O.le (K.add (esym K l 2) (esym K l 2)) (K.mul (psum K l 1) (psum K l 1)) := by
  rw [LibEsym2Var.p1_sq K l]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (LibPsumVarLe.psum2_nn K O l) (O.le_refl (K.add (esym K l 2) (esym K l 2))))

theorem hh2_le (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    O.le (hh K l 2) (K.mul (psum K l 1) (psum K l 1)) := by
  rw [LibH2E2.hh2_eq K l, LibEsym2Var.p1_sq K l]
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ (O.le_refl (K.add (psum K l 2) (esym K l 2))) (LibEsymTP2.esym_nn K O l hx 2))

end LibH2Upper

#print axioms LibH2Upper.two_e2_le
#print axioms LibH2Upper.hh2_le
