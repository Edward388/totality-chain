/-
  hodge/HalfIndec.lean — T41 cycle 857 (goal G566): the q = 2 member of the QFamHalf family for m = 2k,
  [a, a + k, k + 2a, 2k − 4a] (0 < a, 2a < k; balanced by QFamHalf), is indecomposable whenever 3a ≠ k and 4a ≠ k
  (computation: those are exactly the decomposable cases). By Indec4.

  Lean 4 core plus hodge/Indec4, hodge/ThirdIndec (canc), hodge/PairIff (dbl_inj), lib/Semi.
-/
import hodge.Indec4
import hodge.ThirdIndec

namespace HalfIndec
open Indecomp Indec4 BalAppend GcdHand PairIff ThirdIndec

theorem zero_of_sum (a s : Nat) (h : s + a = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a => exact Nat.noConfusion h

theorem half_indec (n k a : Nat) (hm : n + 2 = k + k) (ha0 : 0 < a) (h2 : a + a < k)
    (h3 : a + a + a ≠ k) (h4 : a + a + a + a ≠ k) :
    indec (n + 2) [a, a + k, k + (a + a), (k + k) - (a + a + a + a)] = true := by
  have h4le : a + a + a + a ≤ k + k := by
    have := Nat.add_le_add (Nat.le_of_lt h2) (Nat.le_of_lt h2)
    rw [show a + a + a + a = (a + a) + (a + a) by lib_nat]; exact this
  generalize hz : (k + k) - (a + a + a + a) = z
  have hza : z + (a + a + a + a) = k + k := by rw [← hz]; exact sub_add' _ _ h4le
  have ha_ne : a ≠ 0 := Nat.ne_of_gt ha0
  have hz0 : 0 < z := by
    cases z with
    | zero =>
      rw [Nat.zero_add] at hza
      exact absurd hza (Nat.ne_of_lt (by rw [show a + a + a + a = (a + a) + (a + a) by lib_nat]; exact Nat.add_lt_add h2 h2))
    | succ z => exact Nat.succ_pos z
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) h2
  have lt_m : ∀ v, v < k → v < n + 2 := fun v hv => by rw [hm]; exact Nat.lt_of_lt_of_le hv (Nat.le_add_right k k)
  apply indec4 n
  · exact ha0
  · exact Nat.lt_of_lt_of_le ha0 (Nat.le_add_right a k)
  · exact Nat.lt_of_lt_of_le hk (Nat.le_add_right k _)
  · exact hz0
  · exact lt_m a (Nat.lt_of_le_of_lt (Nat.le_add_right a a) h2)
  · rw [hm, Nat.add_comm a k]; exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_add_right a a) h2) k
  · rw [hm]; exact Nat.add_lt_add_left h2 k
  · rw [hm, ← hza]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le ha0 (Nat.le_add_left a _))
  -- singletons: v + v ≠ k + k
  · rw [hm]; intro e; exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right a a) h2) (dbl_inj a k e)
  · rw [hm]; intro e
    have t : (a + a) + (k + k) = 0 + (k + k) := by rw [show a + a + (k + k) = a + k + (a + k) by lib_nat, e]; lib_nat
    exact ha_ne (zero_of_sum a a (canc (k + k) _ _ t))
  · rw [hm]; intro e
    have t : (a + a + (a + a)) + (k + k) = 0 + (k + k) := by
      rw [show a + a + (a + a) + (k + k) = k + (a + a) + (k + (a + a)) by lib_nat, e]; lib_nat
    exact ha_ne (zero_of_sum a (a + a + a) (by rw [show a + a + a + a = a + a + (a + a) by lib_nat]; exact canc (k + k) _ _ t))
  · rw [hm]; intro e
    -- z + z = k + k and z + 4a = k + k ⇒ z = 4a ⇒ 4a + 4a = 2k ⇒ 4a = k
    have t : z + z = (a + a + a + a) + z := by rw [e, ← hza]; lib_nat
    have zz : z = a + a + a + a := canc z _ _ t
    rw [zz] at e
    exact h4 (dbl_inj _ _ e)
  -- pairs
  · rw [hm]; intro e
    exact Nat.ne_of_lt h2 (canc k _ _ (by rw [show a + a + k = a + (a + k) by lib_nat, e]))
  · rw [hm]; intro e
    exact h3 (canc k _ _ (by rw [show a + a + a + k = a + (k + (a + a)) by lib_nat, e]))
  · rw [hm]; intro e
    -- a + z = z + 4a ⇒ 0 = 3a
    have t1 : a + z = z + (a + a + a + a) := e.trans hza.symm
    have t2 : 0 + a = (a + a + a) + a := canc z _ _ (by rw [show 0 + a + z = a + z by lib_nat, t1]; lib_nat)
    exact ha_ne (zero_of_sum a (a + a) (canc a _ _ t2).symm)
  · rw [hm]; intro e
    have t : (a + a + a) + (k + k) = 0 + (k + k) := by rw [show a + a + a + (k + k) = a + k + (k + (a + a)) by lib_nat, e]; lib_nat
    exact ha_ne (zero_of_sum a (a + a) (canc (k + k) _ _ t))
  · rw [hm]; intro e
    -- (a + k) + z = z + 4a ⇒ k = 3a
    have t : k + (a + z) = (a + a + a) + (a + z) := by rw [show k + (a + z) = a + k + z by lib_nat, e, ← hza]; lib_nat
    exact h3 (canc (a + z) _ _ t).symm
  · rw [hm]; intro e
    -- (k + 2a) + z = z + 4a ⇒ k = 2a
    have t : k + (a + a + z) = (a + a) + (a + a + z) := by rw [show k + (a + a + z) = k + (a + a) + z by lib_nat, e, ← hza]; lib_nat
    exact Nat.ne_of_lt h2 (canc (a + a + z) _ _ t).symm

end HalfIndec

#print axioms HalfIndec.zero_of_sum
#print axioms HalfIndec.half_indec
