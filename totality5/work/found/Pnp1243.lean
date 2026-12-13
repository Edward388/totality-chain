/-
  T330 piece 1243. found/Pnp1243 -- (Pnp699 for the short-read machine of Pnp1237) the cells a block can change are cells of its block map (route
  (a)-2, step (iv): what a block node of the PPST graph determines).

  After b steps the stack of register r is blk ++ bot b u (Pnp671.block_run), where u is the stack at
  the start and bot b u its part below the top b bits. A cell counted from the bottom that lies at
  or above bot b u is the corresponding cell of the block map's stack (cell_end_hi); a cell below it
  is the cell of u (cell_end_lo). So each block decides exactly the cells at least |bot b u| high,
  from its window alone, and leaves the others as they were.
    * nth_hi, cell_hi, cell_end_hi, cell_end_lo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp698
import found.Pnp699
import found.Pnp1240

namespace Found.Pnp1243

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp699 (nth_hi cell_hi)

open Found.Pnp20 (Cfg)
open Found.Pnp671 (bot top_bot top)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp672 (revL nthO cellB len_revL rev_app cell_app)

/-- After a block, the cells at or above the untouched bottom are the block map's cells. -/
theorem cell_end_hi (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (r e : Nat) :
    cellB ((irunW mw xw p b c).regs r) ((bot sz (c.regs r)).length + e) = cellB ((blkS mw xw p b sz c).regs r) e := by
  rw [(block_runS mw xw p b sz hsz c).2 r]
  exact cell_hi _ _ e

/-- After a block, the cells below the untouched bottom are the cells at the start. -/
theorem cell_end_lo (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (r i : Nat) (hi : i < (bot sz (c.regs r)).length) :
    cellB ((irunW mw xw p b c).regs r) i = cellB (c.regs r) i := by
  rw [(block_runS mw xw p b sz hsz c).2 r, cell_app _ _ i hi]
  have e : c.regs r = top sz (c.regs r) ++ bot sz (c.regs r) := (top_bot sz (c.regs r)).symm
  rw [e, cell_app _ _ i hi, <- e]

end Found.Pnp1243

#print axioms Found.Pnp1243.cell_end_hi
#print axioms Found.Pnp1243.cell_end_lo
