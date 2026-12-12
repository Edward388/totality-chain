/-
  lib/QmAm.lean — T46 shared library (G1025): the power-mean inequality (Σ x_i)² ≤ n Σ x_i².

  Ordered commutative ring (YMChain.ORing), lists of length n, no sign assumptions:
    qm_am_gap      n p₂ − s₁² = dd = Σ_{i<j} (x_i − x_j)²
    qm_am          s₁² ≤ n · p₂
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK1

namespace LibQmAm
open DetChain LibRing YMChain LibNewtonK1

variable {R : Type} (K : CRing R) (O : ORing K)

theorem qm_am_gap (l : List R) :
    K.add (K.mul (s1 K l) (s1 K l)) (dd K l) = K.mul (castN K l.length) (p2 K l) := by
  rw [sq_s1 K l, ← dd_identity K l]; lib_ring

/-- **(Σ x_i)² ≤ n Σ x_i².** -/
theorem qm_am (l : List R) : O.le (K.mul (s1 K l) (s1 K l)) (K.mul (castN K l.length) (p2 K l)) := by
  rw [← qm_am_gap K l]
  exact LibPascalLC.congr_le K O (show K.add (K.mul (s1 K l) (s1 K l)) K.zero = K.mul (s1 K l) (s1 K l) by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl _) (dd_nonneg K O l))

end LibQmAm

#print axioms LibQmAm.qm_am_gap
#print axioms LibQmAm.qm_am
