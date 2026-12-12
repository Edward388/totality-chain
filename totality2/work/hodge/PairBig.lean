/-
  hodge/PairBig.lean — T41 cycle 1430 (goal G823 — done): in odd degree each complementary pair has exactly one
  entry above m/2, with no balance hypothesis. For m = 2j + 3 and x < m:
    cancel_le  a + k ≤ b + k ⇒ a ≤ b (hand proof; the core lemma uses propext)
    pair_big   #{a ∈ [x, m − x] : 2a ≥ m} = 1
  (2x = m is impossible by parity, so 2x ≥ m forces 2(m − x) < m and 2x < m forces 2(m − x) > m).
  The elementary reason behind PairsHalf.pairs_half.

  Lean 4 core plus hodge/HalfBig (big), hodge/GcdHand (sub_add'), bsd/TorsionImage (odd_ne_even).
-/
import hodge.HalfBig

namespace PairBig
open HalfBig

theorem cancel_le (a b : Nat) : ∀ k : Nat, a + k ≤ b + k → a ≤ b
  | 0, h => h
  | k + 1, h => cancel_le a b k (Nat.le_of_succ_le_succ h)

theorem pair_big (j x : Nat) (hxm : x < 2 * j + 3) :
    big (2 * j + 3) [x, 2 * j + 3 - x] = 1 := by
  have e := GcdHand.sub_add' x (2 * j + 3) (Nat.le_of_lt hxm)
  generalize 2 * j + 3 - x = y at e ⊢
  -- 2y + 2x = m + m
  have s : 2 * y + 2 * x = (2 * j + 3) + (2 * j + 3) := by rw [← e]; lib_nat
  cases h : Nat.ble (2 * j + 3) (2 * x) with
  | true =>
    have hle : 2 * j + 3 ≤ 2 * x := Nat.le_of_ble_eq_true h
    have hlt : 2 * j + 3 < 2 * x := by
      cases Nat.lt_or_ge (2 * j + 3) (2 * x) with
      | inl l => exact l
      | inr g =>
        have eq : 2 * x = 2 * (j + 1) + 1 := Nat.le_antisymm g (by rw [show 2 * (j + 1) + 1 = 2 * j + 3 by lib_nat]; exact hle)
        exact absurd eq.symm (TorsionImage.odd_ne_even _ _)
    have h2 : 2 * y + (2 * j + 3 + 1) ≤ 2 * y + 2 * x := Nat.add_le_add_left hlt _
    rw [s, show 2 * y + (2 * j + 3 + 1) = (2 * y + 1) + (2 * j + 3) by lib_nat] at h2
    have h3 : 2 * y + 1 ≤ 2 * j + 3 := cancel_le _ _ _ h2
    have hf : Nat.ble (2 * j + 3) (2 * y) = false := by
      cases hb : Nat.ble (2 * j + 3) (2 * y) with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le h3 (Nat.le_of_ble_eq_true hb)) (Nat.lt_irrefl _)
    show (if Nat.ble (2 * j + 3) (2 * x) = true then 1 else 0) + ((if Nat.ble (2 * j + 3) (2 * y) = true then 1 else 0) + 0) = 1
    rw [h, hf]
    rfl
  | false =>
    have hlt : 2 * x < 2 * j + 3 := by
      cases Nat.lt_or_ge (2 * x) (2 * j + 3) with
      | inl l => exact l
      | inr g => rw [Nat.ble_eq_true_of_le g] at h; exact Bool.noConfusion h
    have h2 : 2 * y + (2 * x + 1) ≤ 2 * y + (2 * j + 3) := Nat.add_le_add_left hlt _
    rw [show 2 * y + (2 * x + 1) = (2 * y + 2 * x) + 1 by lib_nat, s,
      show (2 * j + 3) + (2 * j + 3) + 1 = (2 * j + 3 + 1) + (2 * j + 3) by lib_nat,
      show 2 * y + (2 * j + 3) = 2 * y + (2 * j + 3) by rfl] at h2
    have h3 : 2 * j + 3 + 1 ≤ 2 * y := cancel_le _ _ _ h2
    have ht : Nat.ble (2 * j + 3) (2 * y) = true := Nat.ble_eq_true_of_le (Nat.le_of_lt h3)
    show (if Nat.ble (2 * j + 3) (2 * x) = true then 1 else 0) + ((if Nat.ble (2 * j + 3) (2 * y) = true then 1 else 0) + 0) = 1
    rw [h, ht]
    rfl

end PairBig

#print axioms PairBig.cancel_le
#print axioms PairBig.pair_big
