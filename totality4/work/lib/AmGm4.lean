/-
  lib/AmGm4.lean — T46 shared library (G1027): AM–GM for four fourth powers.

  Ordered commutative ring (YMChain.ORing), no sign assumptions:
    amgm4          4xyzw ≤ x⁴ + y⁴ + z⁴ + w⁴
                   (difference = (x²−y²)² + (z²−w²)² + 2(xy − zw)²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AmGm3

namespace LibAmGm4
open DetChain LibRing LibCS LibGron YMChain LibNewtonIneq3

variable {R : Type} (K : CRing R) (O : ORing K)

def q4 (x : R) : R := K.mul (K.mul x x) (K.mul x x)

theorem amgm4 (x y z w : R) :
    O.le (K.mul (K.add (two K) (two K)) (K.mul (K.mul x y) (K.mul z w)))
      (K.add (K.add (q4 K x) (q4 K y)) (K.add (q4 K z) (q4 K w))) := by
  unfold two q4
  lib_o_sos K O [sub K (K.mul x x) (K.mul y y), sub K (K.mul z z) (K.mul w w),
    sub K (K.mul x y) (K.mul z w), sub K (K.mul x y) (K.mul z w)] []

end LibAmGm4

#print axioms LibAmGm4.amgm4
