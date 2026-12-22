/-
  lib/acc/AccFieldCost30.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F30: closed forms of the
  per-level growth TA, WA of the counted fold (AccSatCostB9), the factors of FC and FT in the LF count. With
  cube iteration cb 0 x = x, cb (j+1) x = (cb j x)^3 (so cb j x = x^(3^j)):
      TA j a + 1 ≤ cb j (a + 1)                                                                (ta_le)
      WA j W = 3^j · W                                                                         (wa_eq)
  since T² + T³ + 1 ≤ (T + 1)³. These are the quasi-polynomial factors of the build cost (exponent 3^j with
  j = depth2 N).
    cb, cube_le, mul3_le, ta_le, wa_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost29

namespace LibAccFieldCost30
open LibAccSatCostB9

/-- cube iteration. -/
def cb : Nat → Nat → Nat
  | 0, x => x
  | j + 1, x => cb j x * cb j x * cb j x

theorem cube_le (T : Nat) : T * T + T * T * T + 1 ≤ (T + 1) * (T + 1) * (T + 1) := by
  have e : (T + 1) * (T + 1) * (T + 1) = T * T + T * T * T + 1 + (2 * (T * T) + 3 * T) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem mul3_le {a b : Nat} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

/-- **The term growth.** -/
theorem ta_le (a : Nat) : ∀ j, TA j a + 1 ≤ cb j (a + 1)
  | 0 => Nat.le_refl _
  | j + 1 => by
    show TA j a * TA j a + TA j a * TA j a * TA j a + 1 ≤ cb j (a + 1) * cb j (a + 1) * cb j (a + 1)
    exact Nat.le_trans (cube_le (TA j a)) (mul3_le (ta_le a j))

/-- **The width growth.** -/
theorem wa_eq (W : Nat) : ∀ j, WA j W = 3 ^ j * W
  | 0 => (Nat.one_mul W).symm
  | j + 1 => by
    show WA j W + WA j W + WA j W = 3 ^ j * 3 * W
    rw [wa_eq W j]; generalize 3 ^ j = x; lib_nat

end LibAccFieldCost30

#print axioms LibAccFieldCost30.cube_le
#print axioms LibAccFieldCost30.mul3_le
#print axioms LibAccFieldCost30.ta_le
#print axioms LibAccFieldCost30.wa_eq
