/-
  lib/H2E2.lean — T46 shared library: h_2 through p_2 and e_2.

    hh2_eq      h_2 = p_2 + e_2                  (any commutative ring)
    hh2_two     2 h_2 = p_1² + p_2
    e2_le_hh2   e_2 ≤ h_2                         (ordered ring, no sign conditions)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHPow
import lib.PsumVarLe

namespace LibH2E2
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual

variable {R : Type} (K : CRing R)

theorem hh2_eq : ∀ l : List R, hh K l 2 = K.add (psum K l 2) (esym K l 2)
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | a :: l => by
    show K.add (hh K l 2) (K.mul a (K.add (hh K l 1) (K.mul a (hh K l 0)))) =
      K.add (K.add (K.mul (K.mul K.one a) a) (psum K l 2)) (K.add (esym K l 2) (K.mul a (esym K l 1)))
    rw [hh2_eq l, LibHHPow.hh_one K l, hh_zero K l]; lib_ring

theorem hh2_two (l : List R) :
    K.add (hh K l 2) (hh K l 2) = K.add (K.mul (psum K l 1) (psum K l 1)) (psum K l 2) := by
  rw [hh2_eq K l, LibEsym2Var.p1_sq K l]; lib_ring

theorem e2_le_hh2 (O : ORing K) (l : List R) : O.le (esym K l 2) (hh K l 2) := by
  rw [hh2_eq K l]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (LibPsumVarLe.psum2_nn K O l) (O.le_refl (esym K l 2)))

end LibH2E2

#print axioms LibH2E2.hh2_eq
#print axioms LibH2E2.hh2_two
#print axioms LibH2E2.e2_le_hh2
