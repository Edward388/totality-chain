/-
  lib/WeierSquare.lean — T46 shared library, cycle 785 (G716): completing the square (without division).

    sq_complete   (x, y) ∈ E ⇒ (2y + a₁x + a₃)² = 4x³ + b₂x² + 2b₄x + b₆
    sq_converse   (2y + a₁x + a₃)² = 4x³ + b₂x² + 2b₄x + b₆, 4 not a zero divisor (4z = 0 ⇒ z = 0) ⇒ (x, y) ∈ E
  (If 2 is invertible, E ≅ η² = 4x³ + b₂x² + 2b₄x + b₆ with η = 2y + a₁x + a₃ — the step moving discriminant and point counts to the short form.)
  Lean 4 core only, no axioms.
-/
import lib.WeierShort

namespace LibWeierSquare
open DetChain LibRing LibWeierChord LibWeierInv

variable {R : Type} (K : CRing R) (a1 a2 a3 a4 a6 : R)

def eta (x y : R) : R := K.add (K.add (K.mul (castN K 2) y) (K.mul a1 x)) a3

def quartic (x : R) : R :=
  K.add (K.add (K.add (K.mul (castN K 4) (K.mul (K.mul x x) x)) (K.mul (B2 K a1 a2) (K.mul x x)))
    (K.mul (castN K 2) (K.mul (B4 K a1 a3 a4) x))) (B6 K a3 a6)

/-- **Completing the square.** -/
theorem sq_complete (x y : R) (h : onW K a1 a2 a3 a4 a6 x y) :
    K.mul (eta K a1 a3 x y) (eta K a1 a3 x y) = quartic K a1 a2 a3 a4 a6 x := by
  unfold onW at h; unfold eta quartic B2 B4 B6
  lib_lc K [h] [castN K 4]

/-- **Converse (if 4 is not a zero divisor).** -/
theorem sq_converse (x y : R) (h4 : ∀ z, K.mul (castN K 4) z = K.zero → z = K.zero)
    (h : K.mul (eta K a1 a3 x y) (eta K a1 a3 x y) = quartic K a1 a2 a3 a4 a6 x) : onW K a1 a2 a3 a4 a6 x y := by
  unfold onW
  have e := h4 (K.add (K.add (K.add (K.mul y y) (K.mul (K.mul a1 x) y)) (K.mul a3 y))
    (K.neg (K.add (K.add (K.add (K.mul (K.mul x x) x) (K.mul a2 (K.mul x x))) (K.mul a4 x)) a6))) (by
      unfold eta quartic B2 B4 B6 at h
      lib_lc K [h] [K.one])
  lib_lc K [e] [K.one]

end LibWeierSquare

#print axioms LibWeierSquare.sq_complete
#print axioms LibWeierSquare.sq_converse
