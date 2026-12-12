/-
  lib/NewtonM4b.lean — T46 shared library (G1029): Newton's last inequality for four variables.

  Ordered commutative ring (YMChain.ORing), no sign assumptions:
    e4             x y z w
    newton4_3      8 e₂ e₄ ≤ 3 e₃²          (Newton, m = 4, k = 3: (e₃/4)² ≥ (e₂/6) e₄)
  Certificate (k = 1 Newton for 1/x, cleared of denominators):
    3e₃² − 8e₂e₄ = Σ_{i<j} (x_k x_l (x_i − x_j))²,  {k, l} the complement of {i, j}.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonM4

namespace LibNewtonM4b
open DetChain LibRing LibCS LibGron YMChain LibNewtonIneq3 LibNewtonM4

variable {R : Type} (K : CRing R) (O : ORing K)

def e4 (x y z w : R) : R := K.mul (K.mul x y) (K.mul z w)

/-- **Newton's inequality for four variables, k = 3.** -/
theorem newton4_3 (x y z w : R) :
    O.le (K.mul (K.add (K.add (two K) (two K)) (K.add (two K) (two K))) (K.mul (e2 K x y z w) (e4 K x y z w)))
      (K.mul (three K) (K.mul (e3 K x y z w) (e3 K x y z w))) := by
  unfold two three e2 e3 e4
  lib_o_sos K O [K.mul (K.mul z w) (sub K x y), K.mul (K.mul y w) (sub K x z), K.mul (K.mul y z) (sub K x w), K.mul (K.mul x w) (sub K y z), K.mul (K.mul x z) (sub K y w), K.mul (K.mul x y) (sub K z w)] []

end LibNewtonM4b

#print axioms LibNewtonM4b.newton4_3
