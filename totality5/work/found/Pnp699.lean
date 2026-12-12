/-
  T330 piece 699. found/Pnp699 -- the cells a block can change are cells of its block map (route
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

namespace Found.Pnp699

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp671 (bot blk block_run top_bot top)
open Found.Pnp672 (revL nthO cellB len_revL rev_app cell_app)

theorem nth_hi : forall (A B : List Bool) (e : Nat), nthO (A ++ B) (A.length + e) = nthO B e
  | [], B, e => by
    show nthO B (0 + e) = nthO B e
    rw [Nat.zero_add]
  | x :: A, B, e => by
    show nthO (x :: (A ++ B)) (A.length + 1 + e) = nthO B e
    rw [Found.Pnp698.e1]
    exact nth_hi A B e

/-- Cells above L in B ++ L are the cells of B. -/
theorem cell_hi (B L : List Bool) (e : Nat) : cellB (B ++ L) (L.length + e) = cellB B e := by
  show nthO (revL (B ++ L)) (L.length + e) = nthO (revL B) e
  rw [rev_app, <- len_revL L]
  exact nth_hi (revL L) (revL B) e

/-- After a block, the cells at or above the untouched bottom are the block map's cells. -/
theorem cell_end_hi (p : List Ins) (b : Nat) (c : Cfg) (r e : Nat) :
    cellB ((run p b c).regs r) ((bot b (c.regs r)).length + e) = cellB ((blk p b c).regs r) e := by
  rw [(block_run p b c).2 r]
  exact cell_hi _ _ e

/-- After a block, the cells below the untouched bottom are the cells at the start. -/
theorem cell_end_lo (p : List Ins) (b : Nat) (c : Cfg) (r i : Nat) (hi : i < (bot b (c.regs r)).length) :
    cellB ((run p b c).regs r) i = cellB (c.regs r) i := by
  rw [(block_run p b c).2 r, cell_app _ _ i hi]
  have e : c.regs r = top b (c.regs r) ++ bot b (c.regs r) := (top_bot b (c.regs r)).symm
  rw [e, cell_app _ _ i hi, <- e]

end Found.Pnp699

#print axioms Found.Pnp699.nth_hi
#print axioms Found.Pnp699.cell_hi
#print axioms Found.Pnp699.cell_end_hi
#print axioms Found.Pnp699.cell_end_lo
