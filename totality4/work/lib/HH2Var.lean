/-
  lib/HH2Var.lean — T46 shared library: lower bound of h_2 by p_1² (ordered ring, no sign conditions).

    hh2_var   n = m + 1:  (m + 2) · p_1² ≤ 2 n · h_2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.H2E2

namespace LibHH2Var
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hh2_var (l : List R) (m : Nat) (hm : l.length = m + 1) :
    O.le (K.mul (castN K (m + 2)) (K.mul (psum K l 1) (psum K l 1)))
      (K.mul (castN K (m + 1)) (K.add (hh K l 2) (hh K l 2))) := by
  have h := LibPsumVarLe.psum_var_le K O l
  rw [hm] at h
  rw [LibH2E2.hh2_two K l]
  have hc : castN K (m + 2) = K.add K.one (castN K (m + 1)) := rfl
  rw [hc]
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ h (O.le_refl (K.mul (castN K (m + 1)) (K.mul (psum K l 1) (psum K l 1)))))

end LibHH2Var

#print axioms LibHH2Var.hh2_var
