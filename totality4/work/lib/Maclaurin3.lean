/-
  lib/Maclaurin3.lean — T46 shared library (G1067): Maclaurin's inequalities for three nonnegative variables, cleared form.

    mac3_12     3 e₂ ≤ e₁²                    (any x, y, z; NewtonIneq3.newton3_1)
    mac3_13     27 e₃ ≤ e₁³                   (x, y, z ≥ 0; AmGm3Sum)
    mac3_23     27 e₃² ≤ e₂³                  (x, y, z ≥ 0; AmGm3Sum for xy, yz, zx)
  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AmGm3Sum

namespace LibMaclaurin3
open DetChain LibRing YMChain LibNewtonIneq3 LibAmGm3Sum LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

/-- 27 (xyz)² ≤ (xy + yz + zx)³ for x, y, z ≥ 0. -/
theorem mac3_23 (h10 : K.one ≠ K.zero) (x y z : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) :
    O.le (K.mul (castN K 27) (K.mul (K.mul (K.mul x y) z) (K.mul (K.mul x y) z)))
      (K.mul (K.add (K.add (K.mul x y) (K.mul y z)) (K.mul z x))
        (K.mul (K.add (K.add (K.mul x y) (K.mul y z)) (K.mul z x)) (K.add (K.add (K.mul x y) (K.mul y z)) (K.mul z x)))) := by
  have h := amgm3_sum K O h10 (K.mul x y) (K.mul y z) (K.mul z x) (O.mul_nonneg _ _ hx hy) (O.mul_nonneg _ _ hy hz) (O.mul_nonneg _ _ hz hx)
  exact congr_le K O (by lib_ring) rfl h

/-- 27 xyz ≤ (x + y + z)³ for x, y, z ≥ 0. -/
theorem mac3_13 (h10 : K.one ≠ K.zero) (x y z : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) :
    O.le (K.mul (castN K 27) (K.mul (K.mul x y) z)) (K.mul (K.add (K.add x y) z) (K.mul (K.add (K.add x y) z) (K.add (K.add x y) z))) :=
  amgm3_sum K O h10 x y z hx hy hz

/-- 3 e₂ ≤ e₁² for any x, y, z. -/
theorem mac3_12 (h10 : K.one ≠ K.zero) (x y z : R) :
    O.le (K.mul (three K) (K.add (K.add (K.mul x y) (K.mul y z)) (K.mul z x)))
      (K.mul (K.add (K.add x y) z) (K.add (K.add x y) z)) :=
  newton3_1 K O h10 x y z

end LibMaclaurin3

#print axioms LibMaclaurin3.mac3_23
#print axioms LibMaclaurin3.mac3_13

#print axioms LibMaclaurin3.mac3_12
