/-
  T330 piece 702. found/Pnp702 -- segment contents come from the last block that touched the segment
  (route (a)-2, step (iii) by segments, the PPST block graph with constant in-degree).

  Block m rewrites exactly the cells of register r from beta_m = |bot b u_m| up (Pnp699, Pnp701). It
  touches segment s (cells s * b, ..., s * b + b - 1) when beta_m < s * b + b (touchS). If w is the
  last block before j that touched segment s, then every cell below s * b + b at the start of block j
  is the cell after block w (seg_after); if no block touched it, the initial cell (seg_initS). A
  block's window lies in at most two segments and the cells it rewrites in at most three, so each
  block node has at most 1 + 3k predecessors (one per stack and touched segment, and block j - 1).
  The cell might be the start cell of w rather than a block-map cell; cell_end_hi / cell_end_lo
  (Pnp699) split the two cases, and the second goes one step back along the same segment.
    * touchS; no_touch, seg_after, seg_initS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp701

namespace Found.Pnp702

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp671 (bot)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB lastB_some lastB_gap lastB_none)
open Found.Pnp693 (le_ex')
open Found.Pnp701 (St touchC cell_keep ble_false)

/-- Block m rewrites some cell of segment s of register r. -/
def touchS (p : List Ins) (b : Nat) (c : Cfg) (r s m : Nat) : Bool :=
  !(Nat.ble (s * b + b) (bot b ((St p b c m).regs r)).length)

/-- A block that does not touch segment s rewrites no cell below s * b + b. -/
theorem no_touch (p : List Ins) (b : Nat) (c : Cfg) (r s m i : Nat) (h : touchS p b c r s m = false)
    (hi : i < s * b + b) : touchC p b c r i m = false := by
  have q : Nat.ble (s * b + b) (bot b ((St p b c m).regs r)).length = true := by
    revert h
    show (!(Nat.ble (s * b + b) (bot b ((St p b c m).regs r)).length)) = false -> _
    cases Nat.ble (s * b + b) (bot b ((St p b c m).regs r)).length with
    | true => exact fun _ => rfl
    | false => exact fun e => Bool.noConfusion e
  have hle := Found.Pnp677.ble_le _ _ q
  show Nat.ble (bot b ((St p b c m).regs r)).length i = false
  cases e : Nat.ble (bot b ((St p b c m).regs r)).length i with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le hi hle) (Nat.not_lt_of_le (Found.Pnp677.ble_le _ _ e))

/-- Cells below s * b + b at the start of block j are the cells after the last toucher of segment s. -/
theorem seg_after (p : List Ins) (b : Nat) (c : Cfg) (r s j w : Nat) (hw : lastB (touchS p b c r s) j = some w)
    (i : Nat) (hi : i < s * b + b) :
    cellB ((St p b c (w + 1)).regs r) i = cellB ((St p b c j).regs r) i := by
  obtain ⟨n, hn⟩ := le_ex' (w + 1) j (lastB_some _ j w hw).1
  rw [hn]
  exact cell_keep p b c r i (w + 1) n (fun m hm => no_touch p b c r s (w + 1 + m) i
    (lastB_gap _ j w hw (w + 1 + m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self w) (Nat.le_add_right _ _))
      (by rw [hn]; exact Nat.add_lt_add_left hm _)) hi)

/-- With no earlier toucher of segment s, those cells are the initial cells. -/
theorem seg_initS (p : List Ins) (b : Nat) (c : Cfg) (r s j : Nat) (hn : lastB (touchS p b c r s) j = none)
    (i : Nat) (hi : i < s * b + b) :
    cellB (c.regs r) i = cellB ((St p b c j).regs r) i := by
  have k := cell_keep p b c r i 0 j (fun m hm => by
    rw [Nat.zero_add]; exact no_touch p b c r s m i (lastB_none _ j hn m hm) hi)
  rw [Nat.zero_add] at k
  exact k

end Found.Pnp702

#print axioms Found.Pnp702.no_touch
#print axioms Found.Pnp702.seg_after
#print axioms Found.Pnp702.seg_initS
