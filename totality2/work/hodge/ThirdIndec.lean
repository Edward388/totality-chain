/-
  hodge/ThirdIndec.lean — T41 cycle 847 (goal G557): for odd k and 0 < a < k the ThirdFam character
  [a, a + k, a + 2k, 3k − 3a] (balanced, ThirdFam) is indecomposable, by Indec4: m = 3k is odd, so no entry is m/2,
  and no two entries sum to m (each pair sum equals m only if a = 0, a = k or 2a = k).

  Lean 4 core plus hodge/Indec4 (indec4), hodge/ThirdFam, hodge/PairIff (dbl_inj), bsd/TorsionImage (odd_ne_even),
  hodge/BalAppend (add_cancel), lib/Semi.
-/
import hodge.Indec4
import hodge.ThirdFam

namespace ThirdIndec
open Indecomp Indec4 TorsionImage BalAppend GcdHand PairIff

theorem canc (c x y : Nat) (h : x + c = y + c) : x = y := add_cancel c x y (by rw [Nat.add_comm c x, Nat.add_comm c y]; exact h)

theorem third_indec (n j a : Nat) (hm : n + 2 = (2 * j + 1) + (2 * j + 1) + (2 * j + 1)) (ha0 : 0 < a)
    (hak : a < 2 * j + 1) :
    indec (n + 2) [a, a + (2 * j + 1), a + (2 * j + 1) + (2 * j + 1),
      ((2 * j + 1) + (2 * j + 1) + (2 * j + 1)) - (a + a + a)] = true := by
  generalize hk : 2 * j + 1 = k at hm hak
  have h3a : a + a + a ≤ k + k + k := Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt hak) (Nat.le_of_lt hak)) (Nat.le_of_lt hak)
  generalize hz : (k + k + k) - (a + a + a) = z
  have hza : z + (a + a + a) = k + k + k := by rw [← hz]; exact sub_add' _ _ h3a
  have odd_m : ∀ v, v + v ≠ n + 2 := by
    intro v e
    rw [hm, ← hk] at e
    exact odd_ne_even (3 * j + 1) v (by rw [show 2 * (3 * j + 1) + 1 = 2 * j + 1 + (2 * j + 1) + (2 * j + 1) by lib_nat, ← e]; lib_nat)
  have k_odd : ∀ v, v + v ≠ k := by
    intro v e; rw [← hk] at e; exact odd_ne_even j v (by rw [← e]; lib_nat)
  have a_ne_k : a ≠ k := Nat.ne_of_lt hak
  have a_ne_0 : a ≠ 0 := Nat.ne_of_gt ha0
  have hz0 : 0 < z := by
    cases z with
    | zero => rw [Nat.zero_add] at hza; exact absurd hza (Nat.ne_of_lt (Nat.add_lt_add (Nat.add_lt_add hak hak) hak))
    | succ z => exact Nat.succ_pos z
  have lt_m : ∀ v, v < k → v < n + 2 := fun v hv => by
    rw [hm]; exact Nat.lt_of_lt_of_le hv (Nat.le_trans (Nat.le_add_right k k) (Nat.le_add_right _ k))
  apply indec4 n
  · exact ha0
  · exact Nat.lt_of_lt_of_le ha0 (Nat.le_add_right a _)
  · exact Nat.lt_of_lt_of_le ha0 (Nat.le_trans (Nat.le_add_right a _) (Nat.le_add_right _ _))
  · exact hz0
  · exact lt_m a hak
  · rw [hm]; exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le hak (Nat.le_add_right k k)) k
  · rw [hm]; exact Nat.add_lt_add_right (Nat.add_lt_add_right hak k) k
  · rw [hm, ← hza]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le ha0 (Nat.le_add_left a (a + a)))
  · exact odd_m a
  · exact odd_m _
  · exact odd_m _
  · exact odd_m z
  · -- w + x: a + (a + k) = 3k ⇒ a = k
    intro e; rw [hm] at e
    have t : a + a + k = k + k + k := by rw [show a + a + k = a + (a + k) by lib_nat]; exact e
    exact a_ne_k (dbl_inj a k (canc k _ _ t))
  · -- w + y: a + (a + k + k) = 3k ⇒ a + a = k
    intro e; rw [hm] at e
    have t : a + a + (k + k) = k + (k + k) := by rw [show a + a + (k + k) = a + (a + k + k) by lib_nat, e]; lib_nat
    exact k_odd a (canc (k + k) _ _ t)
  · -- w + z: a + z = 3k = z + 3a ⇒ a + a = 0
    intro e; rw [hm] at e
    have t1 : a + z = z + (a + a + a) := e.trans hza.symm
    have t2 : 0 + a = (a + a) + a := canc z _ _ (by rw [show 0 + a + z = a + z by lib_nat, t1]; lib_nat)
    have : a + a = 0 := (canc a _ _ t2).symm
    exact a_ne_0 (Nat.eq_zero_of_add_eq_zero_left this)
  · -- x + y: (a + k) + (a + k + k) = 3k ⇒ a + a = 0
    intro e; rw [hm] at e
    have t : a + a + (k + k + k) = 0 + (k + k + k) := by
      rw [show a + a + (k + k + k) = a + k + (a + k + k) by lib_nat, e]; lib_nat
    have : a + a = 0 := canc (k + k + k) _ _ t
    exact a_ne_0 (Nat.eq_zero_of_add_eq_zero_left this)
  · -- x + z: (a + k) + z = z + 3a ⇒ k = a + a
    intro e; rw [hm] at e
    have t : k + (a + z) = (a + a) + (a + z) := by
      rw [show k + (a + z) = a + k + z by lib_nat, e, ← hza]; lib_nat
    exact k_odd a (canc (a + z) _ _ t).symm
  · -- y + z: (a + k + k) + z = z + 3a ⇒ k = a
    intro e; rw [hm] at e
    have t : k + k + (a + z) = (a + a) + (a + z) := by
      rw [show k + k + (a + z) = a + k + k + z by lib_nat, e, ← hza]; lib_nat
    exact a_ne_k (dbl_inj k a (canc (a + z) _ _ t)).symm

end ThirdIndec

#print axioms ThirdIndec.canc
#print axioms ThirdIndec.third_indec
