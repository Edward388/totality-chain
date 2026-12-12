/-
  lib/NewtonM4.lean — T46 shared library (G1028): Newton's middle inequality for four variables.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, no sign assumptions:
    e1, e2, e3     elementary symmetric polynomials of x, y, z, w
    newton4_2      9 e₁ e₃ ≤ 4 e₂²            (Newton, m = 4, k = 2: e₂²/36 ≥ (e₁/4)(e₃/4))
  Certificate (found numerically, checked by lib_ring):
    4(4e₂² − 9e₁e₃) = 3 Σ_{i<j} ((x_i − x_j)(x_k + x_l))² + 2 Σ_{pairings} ((x_i − x_j)(x_k − x_l))²,
  {k, l} the complement of {i, j}.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonIneq3

namespace LibNewtonM4
open DetChain LibRing LibCS LibGron YMChain LibNewtonIneq3

variable {R : Type} (K : CRing R) (O : ORing K)

def e1 (x y z w : R) : R := K.add (K.add x y) (K.add z w)
def e2 (x y z w : R) : R :=
  K.add (K.add (K.add (K.mul x y) (K.mul x z)) (K.add (K.mul x w) (K.mul y z))) (K.add (K.mul y w) (K.mul z w))
def e3 (x y z w : R) : R :=
  K.add (K.add (K.mul (K.mul x y) z) (K.mul (K.mul x y) w)) (K.add (K.mul (K.mul x z) w) (K.mul (K.mul y z) w))

/-- **Newton's inequality for four variables, k = 2.** -/
theorem newton4_2 (h10 : K.one ≠ K.zero) (x y z w : R) :
    O.le (K.mul (K.mul (three K) (three K)) (K.mul (e1 K x y z w) (e3 K x y z w)))
      (K.mul (K.add (two K) (two K)) (K.mul (e2 K x y z w) (e2 K x y z w))) := by
  apply cancel_two K O h10
  apply cancel_two K O h10
  unfold two three e1 e2 e3
  lib_o_sos K O [K.mul (sub K x y) (K.add z w),
    K.mul (sub K x y) (K.add z w),
    K.mul (sub K x y) (K.add z w),
    K.mul (sub K x z) (K.add y w),
    K.mul (sub K x z) (K.add y w),
    K.mul (sub K x z) (K.add y w),
    K.mul (sub K x w) (K.add y z),
    K.mul (sub K x w) (K.add y z),
    K.mul (sub K x w) (K.add y z),
    K.mul (sub K y z) (K.add x w),
    K.mul (sub K y z) (K.add x w),
    K.mul (sub K y z) (K.add x w),
    K.mul (sub K y w) (K.add x z),
    K.mul (sub K y w) (K.add x z),
    K.mul (sub K y w) (K.add x z),
    K.mul (sub K z w) (K.add x y),
    K.mul (sub K z w) (K.add x y),
    K.mul (sub K z w) (K.add x y),
    K.mul (sub K x y) (sub K z w),
    K.mul (sub K x y) (sub K z w),
    K.mul (sub K x z) (sub K y w),
    K.mul (sub K x z) (sub K y w),
    K.mul (sub K x w) (sub K y z),
    K.mul (sub K x w) (sub K y z)] []

end LibNewtonM4

#print axioms LibNewtonM4.newton4_2
