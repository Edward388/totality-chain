/-
  bsd/D4ShiftPf.lean — BSD goal T39F-E4-2b (the open cell DiscIso.D4Shift, closed): d4 is invariant under the
  r-shift of (b2, b4, b6). The degree-12 identity is split through the invariants c4, c6 in the scaled variables
  X = 12 b4, Y = 216 b6, s = 6 r, where every step has small coefficients:
      432 d4 (b2, b4, b6) = P (b2, X, Y),   P = c4^3 - c6^2,  c4 = b2^2 - 2X,  c6 = -b2^3 + 3 b2 X - Y,
  and the shift b2 -> b2 + 2s, X -> X + 2 s b2 + 2 s^2, Y -> Y + 6 s X + 6 s^2 b2 + 4 s^3 fixes c4 and c6.
    P, c4, c6     the polynomial and the invariants
    p_c           P = c4^3 - c6^2
    c4_s, c6_s    c4, c6 are fixed by the shift
    p_s           P is fixed by the shift
    g1, g2        the two expansions with the coefficients as atoms
    bridge        432 d4 = P (b2, 12 b4, 216 b6)
    shift_x, shift_y   the shifted b4, b6 in the scaled variables
    cancelK, ne432, cancel432   432 x = 432 y -> x = y (k as an atom)
    d4_shift      DiscIso.D4Shift
  Lean 4 core plus bsd/DiscIso. Proofs by hand.
-/
import bsd.DiscIso

namespace D4ShiftPf
open LibInt

/-- P = c4^3 - c6^2 written out. -/
def P (b X Y : Int) : Int := 3 * (b * b) * (X * X) - 8 * (X * X * X) - Y * Y - 2 * (b * b * b) * Y + 6 * b * X * Y

/-- The invariant c4 in the scaled variables. -/
def c4 (b X : Int) : Int := b * b - 2 * X

/-- The invariant c6 in the scaled variables. -/
def c6 (b X Y : Int) : Int := -(b * b * b) + 3 * b * X - Y

theorem p_c (b X Y : Int) : P b X Y = c4 b X * c4 b X * c4 b X - c6 b X Y * c6 b X Y := by
  dsimp only [P, c4, c6]
  lib_int

theorem c4_s (b X s : Int) : c4 (b + 2 * s) (X + 2 * s * b + 2 * (s * s)) = c4 b X := by
  dsimp only [c4]
  lib_int

theorem c6_s (b X Y s : Int) :
    c6 (b + 2 * s) (X + 2 * s * b + 2 * (s * s)) (Y + 6 * s * X + 6 * (s * s) * b + 4 * (s * s * s)) = c6 b X Y := by
  dsimp only [c6]
  lib_int

/-- **P is fixed by the shift.** -/
theorem p_s (b X Y s : Int) :
    P (b + 2 * s) (X + 2 * s * b + 2 * (s * s)) (Y + 6 * s * X + 6 * (s * s) * b + 4 * (s * s * s)) = P b X Y := by
  rw [p_c, p_c, c4_s, c6_s]

/-- 432 d4 expanded with the factor as an atom. -/
theorem g1 (b2 b4 b6 q : Int) : q * DiscIso.d4 b2 b4 b6
    = q * (b2 * b2 * (b4 * b4)) - q * (b2 * b2 * b2 * b6) - (q * 32) * (b4 * b4 * b4) - (q * 108) * (b6 * b6)
      + (q * 36) * (b2 * b4 * b6) := by
  dsimp only [DiscIso.d4]
  lib_int

/-- P at scaled arguments, with the scales as atoms. -/
theorem g2 (b2 b4 b6 u v : Int) : P b2 (u * b4) (v * b6)
    = (3 * (u * u)) * (b2 * b2 * (b4 * b4)) - (2 * v) * (b2 * b2 * b2 * b6) - (8 * (u * u * u)) * (b4 * b4 * b4)
      - (v * v) * (b6 * b6) + (6 * u * v) * (b2 * b4 * b6) := by
  dsimp only [P]
  lib_int

/-- **432 d4 = P (b2, 12 b4, 216 b6)** (the literal products by computation). -/
theorem bridge (b2 b4 b6 : Int) : 432 * DiscIso.d4 b2 b4 b6 = P b2 (12 * b4) (216 * b6) := by
  rw [g1, g2]
  have n1 : (3 : Int) * (12 * 12) = 432 := rfl
  have n2 : (2 : Int) * 216 = 432 := rfl
  have n3 : (8 : Int) * (12 * 12 * 12) = 432 * 32 := rfl
  have n4 : (216 : Int) * 216 = 432 * 108 := rfl
  have n5 : (6 : Int) * 12 * 216 = 432 * 36 := rfl
  rw [n1, n2, n3, n4, n5]

theorem shift_b (b2 r : Int) : b2 + 12 * r = b2 + 2 * (6 * r) := by lib_int

theorem shift_x (b2 b4 r : Int) :
    12 * (b4 + r * b2 + 6 * (r * r)) = 12 * b4 + 2 * (6 * r) * b2 + 2 * ((6 * r) * (6 * r)) := by lib_int

theorem shift_y (b2 b4 b6 r : Int) :
    216 * (b6 + 2 * r * b4 + r * r * b2 + 4 * (r * r * r))
      = 216 * b6 + 6 * (6 * r) * (12 * b4) + 6 * ((6 * r) * (6 * r)) * b2 + 4 * ((6 * r) * (6 * r) * (6 * r)) := by
  lib_int

/-- k x = k y with k nonzero gives x = y (k an atom). -/
theorem cancelK (k x y : Int) (hk : k ≠ 0) (h : k * x = k * y) : x = y := by
  have e : k * (x - y) = 0 := by
    have e1 : k * (x - y) = k * x - k * y := by lib_int
    rw [e1, h]
    lib_int
  cases LibInt.int_noZD k (x - y) e with
  | inl h4 => exact absurd h4 hk
  | inr h0 =>
    have e2 : x = (x - y) + y := by lib_int
    rw [e2, h0]
    show (0 : Int) + y = y
    lib_int

theorem ne432 : (432 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

/-- 432 x = 432 y gives x = y. -/
theorem cancel432 (x y : Int) (h : 432 * x = 432 * y) : x = y := cancelK 432 x y ne432 h

/-- **The open cell DiscIso.D4Shift holds.** -/
theorem d4_shift : DiscIso.D4Shift := by
  intro b2 b4 b6 r
  apply cancel432
  rw [bridge, bridge, shift_x, shift_y, shift_b]
  exact p_s b2 (12 * b4) (216 * b6) (6 * r)

end D4ShiftPf

#print axioms D4ShiftPf.p_c
#print axioms D4ShiftPf.c4_s
#print axioms D4ShiftPf.c6_s
#print axioms D4ShiftPf.p_s
#print axioms D4ShiftPf.g1
#print axioms D4ShiftPf.g2
#print axioms D4ShiftPf.bridge
#print axioms D4ShiftPf.shift_b
#print axioms D4ShiftPf.shift_x
#print axioms D4ShiftPf.shift_y
#print axioms D4ShiftPf.cancelK
#print axioms D4ShiftPf.ne432
#print axioms D4ShiftPf.cancel432
#print axioms D4ShiftPf.d4_shift
