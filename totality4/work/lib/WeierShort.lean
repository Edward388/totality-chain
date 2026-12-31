/-
  lib/WeierShort.lean — T46 shared library, cycle 784 (G717): invariants of the short form y² = x³ + Ax + B.

    short_b       b₂ = 0, b₄ = 2A, b₆ = 4B, b₈ = −A²
    short_c4      c₄ = −48A
    short_disc    Δ = −16(4A³ + 27B²)
  Lean 4 core only, no axioms.
-/
import lib.WeierInv

namespace LibWeierShort
open DetChain LibRing LibWeierInv

variable {R : Type} (K : CRing R) (A B : R)

theorem short_b2 : B2 K K.zero K.zero = K.zero := by unfold B2; lib_ring
theorem short_b4 : B4 K K.zero K.zero A = K.mul (castN K 2) A := by unfold B4; lib_ring
theorem short_b6 : B6 K K.zero B = K.mul (castN K 4) B := by unfold B6; lib_ring
theorem short_b8 : B8 K K.zero K.zero K.zero A B = K.neg (K.mul A A) := by unfold B8; lib_ring

theorem short_c4 : C4 K K.zero K.zero K.zero A = K.neg (K.mul (castN K 48) A) := by
  show c4b K (B2 K _ _) (B4 K _ _ _) = _
  rw [short_b2, short_b4]; unfold c4b; lib_ring

/-- **Δ = −16(4A³ + 27B²).** -/
theorem short_disc : Dl K K.zero K.zero K.zero A B
    = K.neg (K.mul (castN K 16) (K.add (K.mul (castN K 4) (K.mul (K.mul A A) A)) (K.mul (castN K 27) (K.mul B B)))) := by
  show Dlb K (B2 K _ _) (B4 K _ _ _) (B6 K _ _) (B8 K _ _ _ _ _) = _
  rw [short_b2, short_b4, short_b6, short_b8]; unfold Dlb; lib_ring

end LibWeierShort

#print axioms LibWeierShort.short_c4
#print axioms LibWeierShort.short_disc

#print axioms LibWeierShort.short_b2
#print axioms LibWeierShort.short_b4
#print axioms LibWeierShort.short_b6
#print axioms LibWeierShort.short_b8
