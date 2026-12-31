/-
  lib/ShortPsi4.lean — T46 shared library, cycle 813 (G766): 4-torsion factor ψ₄/(4y) of the short form.

  On y² = x³ + Ax + B (if l·2y = 3x² + A, x₂ = l² − 2x, y₂ = −(y + l(x₂ − x)), then y₂·(2y)³ = −W):
    W = 8y⁴ + (3x² + A)³ − 12xy²(3x² + A)
    psi4_rel     W = −(x⁶ + 5Ax⁴ + 20Bx³ − 5A²x² − 4ABx − 8B² − A³)      (ψ₄ = 4y·(that polynomial))
                 (W + Q = (8y² + 8(x³ + Ax + B) − 12x(3x² + A))·(curve difference), lib_ringz)
  Lean 4 core only, no axioms.
-/
import lib.ShortDisc

namespace LibShortPsi4
open DetChain LibRing LibWeierChord LibWeierDiv

variable {R : Type} (K : CRing R) (A B : R)

def W (x y : R) : R :=
  K.add (K.add (K.mul (castN K 8) (K.mul (K.mul y y) (K.mul y y)))
    (K.mul (K.mul (K.add (K.mul (castN K 3) (K.mul x x)) A) (K.add (K.mul (castN K 3) (K.mul x x)) A)) (K.add (K.mul (castN K 3) (K.mul x x)) A)))
    (K.neg (K.mul (castN K 12) (K.mul (K.mul x (K.mul y y)) (K.add (K.mul (castN K 3) (K.mul x x)) A))))

def Q4 (x : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul x x))
    (K.mul (castN K 5) (K.mul A (K.mul (K.mul x x) (K.mul x x))))) (K.mul (castN K 20) (K.mul B (K.mul (K.mul x x) x))))
    (K.neg (K.mul (castN K 5) (K.mul (K.mul A A) (K.mul x x))))) (K.neg (K.mul (castN K 4) (K.mul (K.mul A B) x))))
    (K.neg (K.mul (castN K 8) (K.mul B B)))) (K.neg (K.mul (K.mul A A) A))

theorem key (x y : R) : sub K (W K A x y) (K.neg (Q4 K A B x))
    = K.mul (K.add (K.add (K.mul (castN K 8) (K.mul y y)) (K.mul (castN K 8) (K.add (K.add (K.mul (K.mul x x) x) (K.mul A x)) B)))
        (K.neg (K.mul (castN K 12) (K.mul x (K.add (K.mul (castN K 3) (K.mul x x)) A)))))
      (Ediff K K.zero K.zero K.zero A B x y) := by
  unfold W Q4 Ediff; lib_ringz

/-- **W = −(ψ₄/4y) (on the curve).** -/
theorem psi4_rel (x y : R) (h : onW K K.zero K.zero K.zero A B x y) : W K A x y = K.neg (Q4 K A B x) := by
  refine LibLC.close K _ _ _ (key K A B x y) ?_
  have : Ediff K K.zero K.zero K.zero A B x y = K.zero := LibLC.sub_zero_of K h
  rw [this]; lib_ringz

end LibShortPsi4

#print axioms LibShortPsi4.psi4_rel

#print axioms LibShortPsi4.key
