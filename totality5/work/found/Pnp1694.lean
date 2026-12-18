/-
  T330 piece 1694. found/Pnp1694 -- the skeleton slots of a node (route (a)-2, PNP_MAP note 91 progress
  343, completeness step H6s-1): the skeleton cell of register r is three consecutive slots (low part,
  high part, length) at off r, off r + s1, off r + s1 + s2 (Pnp1415 tbT, Pnp1419 slot_cell). trip
  lists them for the registers j, j + 1, ..., j + n - 1 in increasing order. When the values have
  widths s1, s2, s3, the registers are spaced by at least s1 + s2 + s3 (off r + s1 + s2 + s3 <= off
  (r + 1)) and the last cell ends below M, the layout is ordered (trip_gap, GapFrom of Pnp1681), so
  its cells are pairwise disjoint and fit (gap_pd, gap_fit). Each slot is an element of the layout
  (trip_elem).

  trip, trip_gap, trip_elem.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1681

namespace Found.Pnp1694

set_option autoImplicit false

open Found.Pnp1679 (Lay ElemD)
open Found.Pnp1681 (GapFrom)

/-- The skeleton slots of registers j, ..., j + n - 1. -/
def trip (off : Nat -> Nat) (s1 s2 : Nat) (f1 f2 f3 : Nat -> Nat -> List Bool) : Nat -> Nat -> Lay
  | _, 0 => []
  | j, n + 1 => (off j, f1 j) :: (off j + s1, f2 j) :: (off j + s1 + s2, f3 j) :: trip off s1 s2 f1 f2 f3 (j + 1) n

theorem trip_gap (M w : Nat) (off : Nat -> Nat) (s1 s2 s3 : Nat) (f1 f2 f3 : Nat -> Nat -> List Bool)
    (h1 : forall r, (f1 r w).length = s1) (h2 : forall r, (f2 r w).length = s2) (h3 : forall r, (f3 r w).length = s3)
    (hsp : forall r, off r + s1 + s2 + s3 <= off (r + 1)) :
    forall (n j lo : Nat), lo <= off j -> off (j + n) <= M -> GapFrom M w lo (trip off s1 s2 f1 f2 f3 j n)
  | 0, j, lo, hl, hM => Nat.le_trans hl (by rw [show j + 0 = j from rfl] at hM; exact hM)
  | n + 1, j, lo, hl, hM => by
    refine ⟨hl, ?_, ?_, ?_⟩
    · show off j + (f1 j w).length <= off j + s1
      rw [h1 j]; exact Nat.le_refl _
    · show off j + s1 + (f2 j w).length <= off j + s1 + s2
      rw [h2 j]; exact Nat.le_refl _
    · show GapFrom M w ((off j + s1 + s2) + (f3 j w).length) (trip off s1 s2 f1 f2 f3 (j + 1) n)
      rw [h3 j]
      apply trip_gap M w off s1 s2 s3 f1 f2 f3 h1 h2 h3 hsp n (j + 1) _ (hsp j)
      rw [show j + 1 + n = j + (n + 1) from Nat.succ_add j n |>.trans (Nat.add_succ j n).symm]
      exact hM

theorem trip_elem (off : Nat -> Nat) (s1 s2 : Nat) (f1 f2 f3 : Nat -> Nat -> List Bool) :
    forall (n j r : Nat), j <= r -> r < j + n ->
      ElemD (off r, f1 r) (trip off s1 s2 f1 f2 f3 j n) /\ ElemD (off r + s1, f2 r) (trip off s1 s2 f1 f2 f3 j n) /\
      ElemD (off r + s1 + s2, f3 r) (trip off s1 s2 f1 f2 f3 j n)
  | 0, j, r, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 (Nat.le_refl _)) (Nat.not_lt_of_le h1)
  | n + 1, j, r, h1, h2 => by
    cases Nat.eq_or_lt_of_le h1 with
    | inl e =>
      rw [<- e]
      exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
    | inr l =>
      have h2' : r < j + 1 + n := by rw [Nat.succ_add]; exact h2
      obtain ⟨a, b, c⟩ := trip_elem off s1 s2 f1 f2 f3 n (j + 1) r l h2'
      exact ⟨Or.inr (Or.inr (Or.inr a)), Or.inr (Or.inr (Or.inr b)), Or.inr (Or.inr (Or.inr c))⟩

end Found.Pnp1694

#print axioms Found.Pnp1694.trip_gap
#print axioms Found.Pnp1694.trip_elem
