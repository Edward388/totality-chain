/-
  lib/AmGm3Sum.lean — T46 shared library (G1059): (x + y + z)³ ≥ 27xyz for x, y, z ≥ 0.

    sym_id      Σ_sym x²y − 6xyz = x(y−z)² + y(z−x)² + z(x−y)²
    amgm3_sum   x, y, z ≥ 0 ⇒ 27xyz ≤ (x+y+z)³
  ((x+y+z)³ − 27xyz = (Σx³ − 3xyz) + 3(Σ_sym x²y − 6xyz), the first part from LibAmGm3.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AmGm3

namespace LibAmGm3Sum
open DetChain LibRing LibCS LibGron YMChain LibNewtonIneq3 LibAmGm3 LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem nn_add0 {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)
theorem sq_nn0 (t : R) : O.le K.zero (K.mul t t) := by lib_o_sos K O [t] []

theorem amgm3_sum (h10 : K.one ≠ K.zero) (x y z : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) :
    O.le (K.mul (castN K 27) (K.mul (K.mul x y) z)) (K.mul (K.add (K.add x y) z) (K.mul (K.add (K.add x y) z) (K.add (K.add x y) z))) := by
  have a := amgm3_nonneg K O h10 x y z hx hy hz
  have b : O.le K.zero (K.add (K.add (K.mul x (K.mul (sub K y z) (sub K y z))) (K.mul y (K.mul (sub K z x) (sub K z x))))
      (K.mul z (K.mul (sub K x y) (sub K x y)))) :=
    nn_add0 K O (nn_add0 K O (O.mul_nonneg _ _ hx (sq_nn0 K O _))
      (O.mul_nonneg _ _ hy (sq_nn0 K O _))) (O.mul_nonneg _ _ hz (sq_nn0 K O _))
  have b3 := O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O 3) b
  unfold three cube at a
  have h1 := O.add_le_add _ _ _ _ a (O.le_refl (K.add (K.mul (castN K 3) (K.add (K.add (K.mul x (K.mul (sub K y z) (sub K y z))) (K.mul y (K.mul (sub K z x) (sub K z x))))
      (K.mul z (K.mul (sub K x y) (sub K x y))))) (K.mul (castN K 24) (K.mul (K.mul x y) z))))
  have h2 := O.add_le_add _ _ _ _ (O.le_refl (K.mul (castN K 27) (K.mul (K.mul x y) z))) b3
  exact O.le_trans _ _ _ (congr_le K O (by lib_ring) rfl h2) (congr_le K O (by lib_ring) (by lib_ring) h1)

end LibAmGm3Sum

#print axioms LibAmGm3Sum.amgm3_sum

#print axioms LibAmGm3Sum.nn_add0
#print axioms LibAmGm3Sum.sq_nn0
