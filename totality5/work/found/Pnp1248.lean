/-
  T330 piece 1248. found/Pnp1248 -- (Pnp708 for the short-read machine of Pnp1237) the source of every cell at the start of a block (route (a)-2,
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
import found.Pnp1247

namespace Found.Pnp1248

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp20 (Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1245 (seg_after)
open Found.Pnp1245 (seg_initS)
open Found.Pnp707 (segI segI_spec)

/-- The last block before j that touched the segment of cell i of register r. -/
def src (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r i j : Nat) : Option Nat :=
  lastB (touchS mw xw p b sz c r (segI sz i)) j

/-- The cell after the source block, or the initial cell. -/
def cellAt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b _sz : Nat) (c : Cfg) (r i : Nat) : Option Nat -> Option Bool
  | some w => cellB ((St mw xw p b c (w + 1)).regs r) i
  | none => cellB (c.regs r) i

/-- Every cell at the start of block j is the cell after its source block. -/
theorem cell_src (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (r i j : Nat) :
    cellB ((St mw xw p b c j).regs r) i = cellAt mw xw p b sz c r i (src mw xw p b sz c r i j) := by
  have hi : i < segI sz i * sz + sz := (segI_spec sz hb i).2
  show cellB ((St mw xw p b c j).regs r) i = cellAt mw xw p b sz c r i (lastB (touchS mw xw p b sz c r (segI sz i)) j)
  cases e : lastB (touchS mw xw p b sz c r (segI sz i)) j with
  | some w => exact (seg_after mw xw p b sz hsz c r (segI sz i) j w e i hi).symm
  | none => exact (seg_initS mw xw p b sz hsz c r (segI sz i) j e i hi).symm

end Found.Pnp1248

#print axioms Found.Pnp1248.cell_src
