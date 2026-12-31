/-
  lib/PowerMean34.lean — T46 shared library (G1063): cubic versus quartic power sums, any entries.

    pm34      p₃⁴ ≤ n p₄³          (from ListCS.p3_sq: p₃² ≤ p₂p₄, and PowerMean4.sq_pm: p₂² ≤ n p₄)
  Ordered commutative ring (YMChain.ORing), no sign assumptions. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ListCS
import lib.PowerMean4
import lib.SqMono

namespace LibPowerMean34
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R) (O : ORing K)

theorem p4_nonneg : ∀ l : List R, O.le K.zero (p4 K l)
  | [] => O.le_refl _
  | x :: l => nn_add K O (sq_nn K O (q2 K x)) (p4_nonneg l)

/-- **p₃⁴ ≤ n p₄³** for any entries. -/
theorem pm34 (l : List R) :
    O.le (K.mul (K.mul (p3 K l) (p3 K l)) (K.mul (p3 K l) (p3 K l)))
      (K.mul (castN K l.length) (K.mul (p4 K l) (K.mul (p4 K l) (p4 K l)))) := by
  have h1 := LibSqMono.sq_le_sq_O K O (sq_nn K O (p3 K l)) (LibListCS.p3_sq K O l)
  have h2 := O.mul_le_mul_right _ _ _ (LibPowerMean4.sq_pm K O l) (sq_nn K O (p4 K l))
  have a : O.le (K.mul (K.mul (p3 K l) (p3 K l)) (K.mul (p3 K l) (p3 K l))) (K.mul (K.mul (p2 K l) (p2 K l)) (K.mul (p4 K l) (p4 K l))) :=
    congr_le K O rfl (by lib_ring) h1
  have c : O.le (K.mul (K.mul (p2 K l) (p2 K l)) (K.mul (p4 K l) (p4 K l))) (K.mul (castN K l.length) (K.mul (p4 K l) (K.mul (p4 K l) (p4 K l)))) :=
    congr_le K O rfl (by lib_ring) h2
  exact O.le_trans _ _ _ a c

end LibPowerMean34

#print axioms LibPowerMean34.pm34

#print axioms LibPowerMean34.p4_nonneg
