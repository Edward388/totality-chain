/-
  T330 piece 708. found/Pnp708 -- the source of every cell at the start of a block (route (a)-2,
  step (iii) in one statement: each cell is read from one computable predecessor).

  For a cell i of register r, src gives the last block before j that touched the segment of i
  (Pnp707.segI), or none. Then the cell at the start of block j is the cell after block src, or the
  initial cell when src is none (cell_src). The source depends only on the touch pattern of the
  segments, so the predecessors of block j are the blocks src for the at most two segments of its
  window per register, together with block j - 1 (Pnp705).
    * src, cellAt; cell_src.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp707

namespace Found.Pnp708

open Found.Pnp20 (Ins Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS seg_after seg_initS)
open Found.Pnp707 (segI segI_spec)

/-- The last block before j that touched the segment of cell i of register r. -/
def src (p : List Ins) (b : Nat) (c : Cfg) (r i j : Nat) : Option Nat :=
  lastB (touchS p b c r (segI b i)) j

/-- The cell after the source block, or the initial cell. -/
def cellAt (p : List Ins) (b : Nat) (c : Cfg) (r i : Nat) : Option Nat -> Option Bool
  | some w => cellB ((St p b c (w + 1)).regs r) i
  | none => cellB (c.regs r) i

/-- Every cell at the start of block j is the cell after its source block. -/
theorem cell_src (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (r i j : Nat) :
    cellB ((St p b c j).regs r) i = cellAt p b c r i (src p b c r i j) := by
  have hi : i < segI b i * b + b := (segI_spec b hb i).2
  show cellB ((St p b c j).regs r) i = cellAt p b c r i (lastB (touchS p b c r (segI b i)) j)
  cases e : lastB (touchS p b c r (segI b i)) j with
  | some w => exact (seg_after p b c r (segI b i) j w e i hi).symm
  | none => exact (seg_initS p b c r (segI b i) j e i hi).symm

end Found.Pnp708

#print axioms Found.Pnp708.cell_src
