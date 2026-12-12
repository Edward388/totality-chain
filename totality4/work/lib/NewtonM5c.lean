/-
  lib/NewtonM5c.lean — T46 shared library (G1032): Newton's last inequality for five variables.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, no sign assumptions:
    e5             a b c d f
    newton5_4      5 e₃ e₅ ≤ 2 e₄²           (Newton, m = 5, k = 4: (e₄/5)² ≥ (e₃/10) e₅)
  Certificate (k = 1 Newton for 1/x, times e₅²): 4e₄² − 10e₃e₅ = Σ_{i<j} ((x_i − x_j) x_a x_b x_c)².
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonM5b

namespace LibNewtonM5c
open DetChain LibRing LibCS LibGron YMChain LibNewtonIneq3 LibNewtonM5 LibNewtonM5b

variable {R : Type} (K : CRing R) (O : ORing K)

def e5 (a b c d f : R) : R := K.mul (K.mul (K.mul (K.mul a b) c) d) f

/-- **Newton's inequality for five variables, k = 4.** -/
theorem newton5_4 (h10 : K.one ≠ K.zero) (a b c d f : R) :
    O.le (K.mul (K.add (two K) (K.add (two K) K.one)) (K.mul (e3 K a b c d f) (e5 K a b c d f)))
      (K.mul (two K) (K.mul (e4 K a b c d f) (e4 K a b c d f))) := by
  apply cancel_two K O h10
  unfold two e3 e4 e5
  lib_o_sos K O [K.mul (sub K a b) (K.mul (K.mul c d) f),
    K.mul (sub K a c) (K.mul (K.mul b d) f),
    K.mul (sub K a d) (K.mul (K.mul b c) f),
    K.mul (sub K a f) (K.mul (K.mul b c) d),
    K.mul (sub K b c) (K.mul (K.mul a d) f),
    K.mul (sub K b d) (K.mul (K.mul a c) f),
    K.mul (sub K b f) (K.mul (K.mul a c) d),
    K.mul (sub K c d) (K.mul (K.mul a b) f),
    K.mul (sub K c f) (K.mul (K.mul a b) d),
    K.mul (sub K d f) (K.mul (K.mul a b) c)] []

end LibNewtonM5c

#print axioms LibNewtonM5c.newton5_4
