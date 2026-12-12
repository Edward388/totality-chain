/-
  T330 piece 732. found/Pnp732 -- the value of a block node and what it covers (route (a)-2,
  step (iv)).

  For block w and register r let lowS be the start of the segment of the window bottom
  (segI beta_w * b) and endH the height after the block. nodeV w r lists the cells lowS, ...,
  endH - 1 after block w (Pnp731.cellsL). Every cell in that range is read off the list
  (nodeV_read). The cells of the segment s = segI beta_w below beta_w are not rewritten by w; they
  come from w', the last earlier block that touched s (Pnp704.out_lo), and w' starts its own list at
  or below them (cover_lo: lowS w' <= s b), so the local rule of w reads them from nodeV w'.
    * lowS, endH, nodeV; le_ex2, sub_ss, add_sub_l, nodeV_read, seg_le, cover_lo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp731
import found.Pnp728

namespace Found.Pnp732

open Found.Pnp20 (Ins Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp713 (mul_step)
open Found.Pnp714 (beta)
open Found.Pnp728 (touch_lt)
open Found.Pnp731 (cellsL nthC cellsL_nth)

def lowS (p : List Ins) (b : Nat) (c : Cfg) (r w : Nat) : Nat := segI b (beta p b c r w) * b

def endH (p : List Ins) (b : Nat) (c : Cfg) (r w : Nat) : Nat := ((St p b c (w + 1)).regs r).length

/-- The cells from lowS to endH after block w. -/
def nodeV (p : List Ins) (b : Nat) (c : Cfg) (r w : Nat) : List (Option Bool) :=
  cellsL ((St p b c (w + 1)).regs r) (lowS p b c r w) (endH p b c r w - lowS p b c r w)

theorem le_ex2 : forall (m n : Nat), m <= n -> Exists fun d => n = m + d
  | 0, n, _ => ⟨n, (Nat.zero_add n).symm⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h => by
    obtain ⟨d, hd⟩ := le_ex2 m n (Nat.le_of_succ_le_succ h)
    exact ⟨d, by rw [hd, Nat.add_right_comm]⟩

theorem sub_ss : forall (n m : Nat), (n + 1) - (m + 1) = n - m
  | _, 0 => rfl
  | n, m + 1 => congrArg Nat.pred (sub_ss n m)

theorem add_sub_l : forall (m k : Nat), (m + k) - m = k
  | 0, k => Nat.zero_add k
  | m + 1, k => by
    rw [Nat.add_right_comm, sub_ss]
    exact add_sub_l m k

/-- Cells in the range of the node are read off its value. -/
theorem nodeV_read (p : List Ins) (b : Nat) (c : Cfg) (r w e : Nat)
    (h : lowS p b c r w + e < endH p b c r w) :
    nthC (nodeV p b c r w) e = cellB ((St p b c (w + 1)).regs r) (lowS p b c r w + e) := by
  refine cellsL_nth _ _ _ e ?_
  obtain ⟨d, hd⟩ := le_ex2 (lowS p b c r w + e + 1) (endH p b c r w) (Nat.succ_le_of_lt h)
  show e < endH p b c r w - lowS p b c r w
  rw [hd, Nat.add_assoc, Nat.add_assoc, add_sub_l, <- Nat.add_assoc]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self e) (Nat.le_add_right _ d)

/-- A block that touched segment s has its segment index at most s. -/
theorem seg_le (b : Nat) (hb : 1 <= b) (beta s : Nat) (h : beta < s * b + b) : segI b beta <= s := by
  cases Nat.lt_or_ge s (segI b beta) with
  | inr hg => exact hg
  | inl hl =>
    exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans (mul_step b s _ hl) (segI_spec b hb beta).1))
      (Nat.lt_irrefl _)

/-- The previous toucher of segment s starts its value at or below s b. -/
theorem cover_lo (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (r s w w' : Nat)
    (hw : lastB (touchS p b c r s) w = some w') : lowS p b c r w' <= s * b := by
  have t := touch_lt p b c r s w' (lastB_some _ w w' hw).2
  exact Nat.mul_le_mul_right b (seg_le b hb _ s t)

end Found.Pnp732

#print axioms Found.Pnp732.le_ex2
#print axioms Found.Pnp732.sub_ss
#print axioms Found.Pnp732.add_sub_l
#print axioms Found.Pnp732.nodeV_read
#print axioms Found.Pnp732.seg_le
#print axioms Found.Pnp732.cover_lo
