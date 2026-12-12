/-
  T330 piece 674. found/Pnp674 -- the cells a block reads come from the last block that touched
  their segment (route (a)-2: the in-degree of the PPST block graph on a stack machine).

  Cut the cells of a stack, counted from the bottom, into segments of b cells; segment s holds
  the cells s*b, ..., s*b + b - 1. A block that starts at height h touches only cells at least
  h - b (Pnp672), so a block starting at height at least s*b + 2*b does not touch segment s. If
  none of the blocks w + 1, ..., w + n touches segment s in this sense, every cell of segment s at
  the start of block w + 1 + n is the cell after block w (seg_from). A block reading a window of b
  cells meets at most two segments, so its inputs come from the previous block and, for each
  stack, at most two earlier blocks: the block graph has in-degree at most 1 + 2k.
    * Away; away_cell, seg_from.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp673

namespace Found.Pnp674

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp672 (cellB)
open Found.Pnp673 (cells_from)

/-- The block starting with configuration c stays away from segment s of register r. -/
def Away (b s r : Nat) (c : Cfg) : Prop := s * b + b + b <= (c.regs r).length

theorem away_cell (b s r i : Nat) (c : Cfg) (hi : i < s * b + b) (h : Away b s r c) :
    i + b < (c.regs r).length :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi b) h

/-- If blocks w + 1, ..., w + n stay away from segment s, its cells after block w are its cells at
    the start of block w + 1 + n. -/
theorem seg_from (p : List Ins) (b : Nat) (c : Cfg) (r s w n : Nat)
    (h : forall m, m < n -> Away b s r (run p (b * (w + 1 + m)) c)) (i : Nat) (hi : i < s * b + b) :
    cellB ((run p (b * (w + 1)) c).regs r) i = cellB ((run p (b * (w + 1 + n)) c).regs r) i :=
  cells_from p b c r i (w + 1) n (fun m hm => away_cell b s r i _ hi (h m hm))

end Found.Pnp674

#print axioms Found.Pnp674.away_cell
#print axioms Found.Pnp674.seg_from
