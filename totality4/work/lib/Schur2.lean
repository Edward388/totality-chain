/-
  lib/Schur2.lean — T46 shared library (G1056): Schur's inequality (t = 2) for all elements of an ordered ring.

    schur2_id    2 Σ x²(x−y)(x−z) = Σ (x−y)²(x+y−z)²
    schur2       1 ≠ 0 ⇒ 0 ≤ x²(x−y)(x−z) + y²(y−x)(y−z) + z²(z−x)(z−y)     (no sign assumptions)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonIneq3

namespace LibSchur2
open DetChain LibRing LibCS LibGron YMChain LibNewtonIneq3

variable {R : Type} (K : CRing R) (O : ORing K)

def S2 (x y z : R) : R :=
  K.add (K.add (K.mul (K.mul x x) (K.mul (sub K x y) (sub K x z))) (K.mul (K.mul y y) (K.mul (sub K y x) (sub K y z))))
    (K.mul (K.mul z z) (K.mul (sub K z x) (sub K z y)))

theorem schur2_id (x y z : R) : K.mul (S2 K x y z) (two K)
    = K.add (K.add (K.mul (K.mul (sub K x y) (K.add (sub K x z) y)) (K.mul (sub K x y) (K.add (sub K x z) y)))
        (K.mul (K.mul (sub K y z) (K.add (sub K y x) z)) (K.mul (sub K y z) (K.add (sub K y x) z))))
        (K.mul (K.mul (sub K z x) (K.add (sub K z y) x)) (K.mul (sub K z x) (K.add (sub K z y) x))) := by
  unfold S2 two; lib_ring

/-- **Schur's inequality (t = 2)**, valid for all x, y, z. -/
theorem schur2 (h10 : K.one ≠ K.zero) (x y z : R) : O.le K.zero (S2 K x y z) := by
  apply cancel_two K O h10
  show O.le (K.mul K.zero (two K)) (K.mul (S2 K x y z) (two K))
  rw [schur2_id]; unfold two
  lib_o_sos K O [K.mul (sub K x y) (K.add (sub K x z) y), K.mul (sub K y z) (K.add (sub K y x) z),
    K.mul (sub K z x) (K.add (sub K z y) x)] []

end LibSchur2

#print axioms LibSchur2.schur2_id
#print axioms LibSchur2.schur2
