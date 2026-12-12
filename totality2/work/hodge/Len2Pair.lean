/-
  hodge/Len2Pair.lean — T41 cycle 1369 (goal G808 — done): balanced length-2 characters are complementary pairs,
  every degree m ≥ 2. If 0 < a, b < m and [a, b] is balanced, then
    len2_pair   a + b = m
  (the unit t = 1: 2(⟨a⟩ + ⟨b⟩) = 2m). With PairsSplit.bal_of_pairs the converse holds, so the length-2 classification
  is complete for every m; with PairPeel this is the base of the pair peeling.

  Lean 4 core plus hodge/FamIndec3 (bal_unit), hodge/APPairIrrGen (gcd_one), hodge/ModHand (mod_lt'),
  hodge/BalAppend (add_cancel).
-/
import hodge.FamIndec3
import hodge.APPairIrrGen
import hodge.ModHand
import hodge.BalAppend

namespace Len2Pair
open Indecomp

theorem double_cancel : ∀ x y : Nat, x + x = y + y → x = y
  | 0, 0, _ => rfl
  | 0, y + 1, h => by
    have h' : 0 = (y + y + 1) + 1 := by rw [show y + 1 + (y + 1) = (y + y + 1) + 1 by lib_nat] at h; exact h
    exact Nat.noConfusion h'
  | x + 1, 0, h => by
    have h' : (x + x + 1) + 1 = 0 := by rw [show x + 1 + (x + 1) = (x + x + 1) + 1 by lib_nat] at h; exact h
    exact Nat.noConfusion h'
  | x + 1, y + 1, h => by
    have h' : (x + x) + 2 = (y + y) + 2 := by
      rw [show x + 1 + (x + 1) = (x + x) + 2 by lib_nat, show y + 1 + (y + 1) = (y + y) + 2 by lib_nat] at h; exact h
    have := double_cancel x y (Nat.succ.inj (Nat.succ.inj h'))
    rw [this]

theorem len2_pair (m a b : Nat) (hm : 1 < m) (ha : a < m) (hb : b < m) (hbal : bal m [a, b] = true) : a + b = m := by
  have hu := FamIndec3.bal_unit m 1 [a, b] hbal hm (APPairIrrGen.gcd_one m)
  have e : tsum m 1 [a, b] = a + b := by
    show (1 * a) % m + ((1 * b) % m + 0) = a + b
    rw [Nat.one_mul, Nat.one_mul, ModHand.mod_lt' a m ha, ModHand.mod_lt' b m hb, Nat.add_zero]
  rw [e] at hu
  have hu' : (a + b) + (a + b) = m + m := by rw [hu]; show (0 + 1 + 1) * m = m + m; lib_nat
  exact double_cancel _ _ hu'

end Len2Pair

#print axioms Len2Pair.double_cancel
#print axioms Len2Pair.len2_pair
