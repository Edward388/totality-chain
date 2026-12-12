/-
  T330 piece 878. found/Pnp878 -- binary values determine their bits (route (a)-3: the check
  circuit computes the address of a neighbour as bits whose number is the address plus or minus
  one; to say that a copy of the table circuit is asked for the cell at that number, the bits must
  be determined by the number).

  The value of the first m bits is below 2^m (valB_lt). Two bit functions with the same value on
  the first m bits agree on those bits (valB_inj).
    * bv_le, valB_lt, eq_cancel, no_top, valB_inj.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp854
import found.Pnp834

namespace Found.Pnp878

open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Pnp854 (valB)

theorem bv_le (P : Nat) : forall b : Bool, P * bv b <= P
  | false => Nat.zero_le _
  | true => Nat.le_of_eq (Nat.mul_one P)

theorem valB_lt (f : Nat -> Bool) : forall m, valB f m < pow2 m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.add_lt_add_of_lt_of_le (valB_lt f m) (bv_le (pow2 m) (f m))

theorem eq_cancel (a b k : Nat) (h : a + k = b + k) : a = b :=
  Nat.le_antisymm (Found.Pnp834.le_cancel_r a b k (Nat.le_of_eq h)) (Found.Pnp834.le_cancel_r b a k (Nat.le_of_eq h.symm))

/-- If A, B < P then A + P = B is impossible. -/
theorem no_top (A B P : Nat) (hB : B < P) (h : A + P = B) : False :=
  Nat.lt_irrefl P (Nat.lt_of_le_of_lt (h ▸ Nat.le_add_left P A) hB)

theorem valB_inj (f g : Nat -> Bool) : forall m, valB f m = valB g m -> forall i, i < m -> f i = g i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, h, i, hi => by
    have h' : valB f m + pow2 m * bv (f m) = valB g m + pow2 m * bv (g m) := h
    have top : f m = g m := by
      cases ef : f m with
      | false =>
        cases eg : g m with
        | false => rfl
        | true =>
          rw [ef, eg] at h'
          have h2 : valB f m + pow2 m * 0 = valB g m + pow2 m * 1 := h'
          rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h2
          have e2 : valB g m + pow2 m = valB f m := h2.symm
          exact absurd (no_top _ _ _ (valB_lt f m) e2) id
      | true =>
        cases eg : g m with
        | true => rfl
        | false =>
          rw [ef, eg] at h'
          have h2 : valB f m + pow2 m * 1 = valB g m + pow2 m * 0 := h'
          rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h2
          have e2 : valB f m + pow2 m = valB g m := h2
          exact absurd (no_top _ _ _ (valB_lt g m) e2) id
    rw [top] at h'
    have low : valB f m = valB g m := eq_cancel _ _ _ h'
    cases Nat.lt_or_ge i m with
    | inl lt => exact valB_inj f g m low i lt
    | inr ge =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) ge]
      exact top

end Found.Pnp878

#print axioms Found.Pnp878.bv_le
#print axioms Found.Pnp878.valB_lt
#print axioms Found.Pnp878.eq_cancel
#print axioms Found.Pnp878.no_top
#print axioms Found.Pnp878.valB_inj
