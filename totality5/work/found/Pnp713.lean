/-
  T330 piece 713. found/Pnp713 -- the segment of a cell is unique, and the window of a block meets
  only the segments segI beta and segI beta + 1 (route (a)-2, step (iii): which predecessors a block
  reads).

  If s * b <= i < s * b + b and s' * b <= i < s' * b + b then s = s' (seg_unique; s < s' would give
  s * b + b <= s' * b). So segI b i (Pnp707) is the only segment of i (segI_eq). For the bottom beta
  of a block's window and a window cell i with beta <= i < beta + b, segI b i is segI b beta or
  segI b beta + 1 (win_seg).
    * mul_step, seg_unique, segI_eq, win_seg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp708

namespace Found.Pnp713

open Found.Pnp707 (segI segI_spec)

/-- s < s' gives s * b + b <= s' * b. -/
theorem mul_step (b s : Nat) : forall s', s < s' -> s * b + b <= s' * b
  | 0, h => absurd h (Nat.not_lt_zero s)
  | s' + 1, h => by
    rw [Nat.succ_mul]
    cases Nat.lt_or_ge s s' with
    | inl hl => exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ b) (mul_step b s s' hl)) b
    | inr hg =>
      have e : s = s' := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]; exact Nat.le_refl _

theorem seg_unique (b i s s' : Nat) (h1 : s * b <= i) (h2 : i < s * b + b) (h3 : s' * b <= i)
    (h4 : i < s' * b + b) : s = s' := by
  cases Nat.lt_or_ge s s' with
  | inl hl => exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans (mul_step b s s' hl) h3)) (Nat.lt_irrefl i)
  | inr hg =>
    cases Nat.lt_or_ge s' s with
    | inl hl => exact absurd (Nat.lt_of_lt_of_le h4 (Nat.le_trans (mul_step b s' s hl) h1)) (Nat.lt_irrefl i)
    | inr hg2 => exact Nat.le_antisymm hg2 hg

theorem segI_eq (b : Nat) (hb : 1 <= b) (i s : Nat) (h1 : s * b <= i) (h2 : i < s * b + b) : segI b i = s :=
  seg_unique b i (segI b i) s (segI_spec b hb i).1 (segI_spec b hb i).2 h1 h2

/-- A window cell lies in the segment of the window bottom or the next one. -/
theorem win_seg (b : Nat) (hb : 1 <= b) (beta i : Nat) (h1 : beta <= i) (h2 : i < beta + b) :
    segI b i = segI b beta \/ segI b i = segI b beta + 1 := by
  have sp := segI_spec b hb beta
  cases Nat.lt_or_ge i (segI b beta * b + b) with
  | inl hl => exact Or.inl (segI_eq b hb i _ (Nat.le_trans sp.1 h1) hl)
  | inr hg =>
    refine Or.inr (segI_eq b hb i _ (by rw [Nat.succ_mul]; exact hg) ?_)
    rw [Nat.succ_mul]
    exact Nat.lt_of_lt_of_le h2 (Nat.add_le_add_right (Nat.le_of_lt sp.2) b)

end Found.Pnp713

#print axioms Found.Pnp713.mul_step
#print axioms Found.Pnp713.seg_unique
#print axioms Found.Pnp713.segI_eq
#print axioms Found.Pnp713.win_seg
