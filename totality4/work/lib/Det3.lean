/-
  lib/Det3.lean — T46 shared library, cycle 289: 3×3 determinant (Sarrus).

    det_three   det 3 A = a₀₀a₁₁a₂₂ + a₀₁a₁₂a₂₀ + a₀₂a₁₀a₂₁ − a₀₂a₁₁a₂₀ − a₀₀a₁₂a₂₁ − a₀₁a₁₀a₂₂
  (Follows Det.det_two; three terms of the first-row expansion and det_two of each minor.)
  Lean 4 core only, no axioms.
-/
import lib.Det

namespace LibDet3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

def sarrus (A : Nat → Nat → R) : R :=
  K.add (K.add (K.add (K.mul (K.mul (A 0 0) (A 1 1)) (A 2 2)) (K.mul (K.mul (A 0 1) (A 1 2)) (A 2 0)))
    (K.mul (K.mul (A 0 2) (A 1 0)) (A 2 1)))
    (K.neg (K.add (K.add (K.mul (K.mul (A 0 2) (A 1 1)) (A 2 0)) (K.mul (K.mul (A 0 0) (A 1 2)) (A 2 1)))
      (K.mul (K.mul (A 0 1) (A 1 0)) (A 2 2))))

/-- **3×3 determinant.** -/
theorem det_three (A : Nat → Nat → R) : det K 3 A = sarrus K A := by
  show sum (toSemi K) _ (rng 3) = _
  rw [sum_rng_succ, sum_rng_succ, sum_rng_succ, det_two, det_two, det_two]
  show K.add (K.add (K.add K.zero
      (K.mul (K.mul K.one (A 0 0)) (det2 K (A 1 1) (A 1 2) (A 2 1) (A 2 2))))
      (K.mul (K.mul (K.mul K.one (K.neg K.one)) (A 0 1)) (det2 K (A 1 0) (A 1 2) (A 2 0) (A 2 2))))
      (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (A 0 2)) (det2 K (A 1 0) (A 1 1) (A 2 0) (A 2 1))) = _
  unfold det2 sarrus; lib_ring

end LibDet3

#print axioms LibDet3.det_three
