/-
  lib/ShortDup.lean — T46 shared library, cycle 811 (G764): duplication formula and ψ₃ for the short form y² = x³ + Ax + B.

    short_dup    (x, y) on the curve ⇒ (3x² + A)² − 2x·(2y)² = (x² − A)² − 8Bx          (division-free form of x(2P)·4y²)
    short_psi3   (3x² + A)² − 3x·(2y)² = −(3x⁴ + 6Ax² + 12Bx − A²)               (3-torsion: ψ₃ = 3x⁴ + 6Ax² + 12Bx − A²)
  Lean 4 core only, no axioms.
-/
import lib.WeierDiv

namespace LibShortDup
open DetChain LibRing LibWeierChord LibWeierInv LibWeierDiv

variable {R : Type} (K : CRing R) (A B : R)

theorem short_dup (x y : R) (h : onW K K.zero K.zero K.zero A B x y) :
    K.add (K.mul (K.add (K.mul (castN K 3) (K.mul x x)) A) (K.add (K.mul (castN K 3) (K.mul x x)) A))
        (K.neg (K.mul (K.mul (castN K 2) x) (K.mul (K.mul (castN K 2) y) (K.mul (castN K 2) y))))
      = K.add (K.mul (K.add (K.mul x x) (K.neg A)) (K.add (K.mul x x) (K.neg A))) (K.neg (K.mul (castN K 8) (K.mul B x))) := by
  have key : sub K (K.add (K.mul (K.add (K.mul (castN K 3) (K.mul x x)) A) (K.add (K.mul (castN K 3) (K.mul x x)) A))
        (K.neg (K.mul (K.mul (castN K 2) x) (K.mul (K.mul (castN K 2) y) (K.mul (castN K 2) y))))) (K.add (K.mul (K.add (K.mul x x) (K.neg A)) (K.add (K.mul x x) (K.neg A))) (K.neg (K.mul (castN K 8) (K.mul B x))))
      = K.mul (K.neg (K.mul (castN K 8) x)) (Ediff K K.zero K.zero K.zero A B x y) := by
    unfold Ediff; lib_ringz
  refine LibLC.close K _ _ _ key ?_
  have : Ediff K K.zero K.zero K.zero A B x y = K.zero := LibLC.sub_zero_of K h
  rw [this]; lib_ring

theorem short_psi3 (x y : R) (h : onW K K.zero K.zero K.zero A B x y) :
    K.add (K.mul (K.add (K.mul (castN K 3) (K.mul x x)) A) (K.add (K.mul (castN K 3) (K.mul x x)) A))
        (K.neg (K.mul (K.mul (castN K 3) x) (K.mul (K.mul (castN K 2) y) (K.mul (castN K 2) y))))
      = K.neg (K.add (K.add (K.add (K.mul (castN K 3) (K.mul (K.mul x x) (K.mul x x))) (K.mul (castN K 6) (K.mul A (K.mul x x))))
          (K.mul (castN K 12) (K.mul B x))) (K.neg (K.mul A A))) := by
  have key : sub K (K.add (K.mul (K.add (K.mul (castN K 3) (K.mul x x)) A) (K.add (K.mul (castN K 3) (K.mul x x)) A))
        (K.neg (K.mul (K.mul (castN K 3) x) (K.mul (K.mul (castN K 2) y) (K.mul (castN K 2) y))))) (K.neg (K.add (K.add (K.add (K.mul (castN K 3) (K.mul (K.mul x x) (K.mul x x))) (K.mul (castN K 6) (K.mul A (K.mul x x))))
          (K.mul (castN K 12) (K.mul B x))) (K.neg (K.mul A A))))
      = K.mul (K.neg (K.mul (castN K 12) x)) (Ediff K K.zero K.zero K.zero A B x y) := by
    unfold Ediff; lib_ringz
  refine LibLC.close K _ _ _ key ?_
  have : Ediff K K.zero K.zero K.zero A B x y = K.zero := LibLC.sub_zero_of K h
  rw [this]; lib_ring

end LibShortDup

#print axioms LibShortDup.short_dup
#print axioms LibShortDup.short_psi3
