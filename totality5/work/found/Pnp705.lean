/-
  T330 piece 705. found/Pnp705 -- a window of b cells lies in two consecutive segments (route (a)-2,
  step (iii): in-degree at most two per stack for reading).

  For b >= 1 every position beta lies in some segment s: s * b <= beta < s * b + b (seg_of, by
  induction on beta, no division). If beta < s * b + b, every i < beta + b lies below
  s * b + b or in segment s + 1 (two_segs). With Pnp702.seg_after: the window of block j, the cells from beta_j up to
  its start height (at most b of them), is read from the outputs of the last touchers of two
  segments per stack (window_two).
    * seg_of, two_segs, window_two.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp704

namespace Found.Pnp705

open Found.Pnp20 (Ins Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS seg_after)

theorem seg_of (b : Nat) (hb : 1 <= b) : forall beta : Nat, Exists fun s => s * b <= beta /\ beta < s * b + b
  | 0 => ⟨0, by rw [Nat.zero_mul]; exact Nat.zero_le 0, by rw [Nat.zero_mul, Nat.zero_add]; exact hb⟩
  | beta + 1 => by
    obtain ⟨s, h1, h2⟩ := seg_of b hb beta
    cases Nat.lt_or_ge (beta + 1) (s * b + b) with
    | inl hl => exact ⟨s, Nat.le_succ_of_le h1, hl⟩
    | inr hg =>
      have e : beta + 1 = s * b + b := Nat.le_antisymm (Nat.succ_le_of_lt h2) hg
      refine ⟨s + 1, ?_, ?_⟩
      · rw [Nat.succ_mul, e]; exact Nat.le_refl _
      · rw [Nat.succ_mul, e]; exact Nat.lt_add_of_pos_right hb

/-- A window of b cells from beta lies below the end of segment s + 1. -/
theorem two_segs (b s beta i : Nat) (h1 : beta < s * b + b) (h3 : i < beta + b) :
    i < s * b + b \/ (s * b + b <= i /\ i < (s + 1) * b + b) := by
  cases Nat.lt_or_ge i (s * b + b) with
  | inl hl => exact Or.inl hl
  | inr hg =>
    refine Or.inr ⟨hg, ?_⟩
    rw [Nat.succ_mul]
    exact Nat.lt_of_lt_of_le h3 (Nat.add_le_add_right (Nat.le_of_lt h1) b)

/-- Each window cell of block j is a cell after the last toucher of segment s or of segment s + 1. -/
theorem window_two (p : List Ins) (b : Nat) (c : Cfg) (r s j beta i : Nat) (h1 : beta < s * b + b)
    (h3 : i < beta + b) (w0 w1 : Nat) (hw0 : lastB (touchS p b c r s) j = some w0)
    (hw1 : lastB (touchS p b c r (s + 1)) j = some w1) :
    cellB ((St p b c j).regs r) i = cellB ((St p b c (w0 + 1)).regs r) i \/
      cellB ((St p b c j).regs r) i = cellB ((St p b c (w1 + 1)).regs r) i := by
  cases two_segs b s beta i h1 h3 with
  | inl q => exact Or.inl (seg_after p b c r s j w0 hw0 i q).symm
  | inr q => exact Or.inr (seg_after p b c r (s + 1) j w1 hw1 i q.2).symm

end Found.Pnp705

#print axioms Found.Pnp705.seg_of
#print axioms Found.Pnp705.two_segs
#print axioms Found.Pnp705.window_two
