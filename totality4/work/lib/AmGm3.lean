/-
  lib/AmGm3.lean — T46 shared library (G1026): AM–GM for three variables.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0:
    amgm3          0 ≤ x + y + z ⇒ 3xyz ≤ x³ + y³ + z³
                   (2(x³+y³+z³ − 3xyz) = (x+y+z)((x−y)² + (y−z)² + (z−x)²))
    amgm3_nonneg   x, y, z ≥ 0 ⇒ 3xyz ≤ x³ + y³ + z³
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonIneq3

namespace LibAmGm3
open DetChain LibRing LibCS LibGron YMChain LibNewtonIneq3 LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def cube (x : R) : R := K.mul x (K.mul x x)

theorem amgm3 (h10 : K.one ≠ K.zero) (x y z : R) (hs : O.le K.zero (K.add (K.add x y) z)) :
    O.le (K.mul (three K) (K.mul (K.mul x y) z)) (K.add (K.add (cube K x) (cube K y)) (cube K z)) := by
  have q : O.le K.zero (K.add (K.add (K.mul (sub K x y) (sub K x y)) (K.mul (sub K y z) (sub K y z))) (K.mul (sub K z x) (sub K z x))) := by
    lib_o_sos K O [sub K x y, sub K y z, sub K z x] []
  have hq := O.mul_nonneg _ _ hs q
  apply cancel_two K O h10
  unfold two three cube; lib_o_sos K O [] [hq]

theorem amgm3_nonneg (h10 : K.one ≠ K.zero) (x y z : R)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) :
    O.le (K.mul (three K) (K.mul (K.mul x y) z)) (K.add (K.add (cube K x) (cube K y)) (cube K z)) :=
  amgm3 K O h10 x y z
    (congr_le K O (show K.add (K.add K.zero K.zero) K.zero = K.zero by lib_ring) rfl
      (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hx hy) hz))

end LibAmGm3

#print axioms LibAmGm3.amgm3
#print axioms LibAmGm3.amgm3_nonneg
