/-
  T330 piece 704. found/Pnp704 -- the output cells of a block node by recursion along a segment
  (route (a)-2, step (iv): the local rule of a node in the PPST graph).

  Let beta_w = |bot b u_w| for the start stack u_w of block w, and take a cell i of segment s
  (i < s * b + b). After block w the cell is
    * the cell e of the block map, if i = beta_w + e (out_hi);
    * otherwise the cell after w', the last block before w that touched segment s (out_lo), or the
      initial cell if there is none (out_lo0).
  So the guessed contents of the touched segments after each block are checked by one local rule
  per node, reading the block map of w and the outputs of at most one earlier node per segment.
    * out_hi, out_lo, out_lo0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp702

namespace Found.Pnp704

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp671 (bot blk)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp699 (cell_end_hi cell_end_lo)
open Found.Pnp701 (St st_succ)
open Found.Pnp702 (touchS seg_after seg_initS)

/-- A cell at or above beta_w after block w is a cell of the block map. -/
theorem out_hi (p : List Ins) (b : Nat) (c : Cfg) (r w e : Nat) :
    cellB ((St p b c (w + 1)).regs r) ((bot b ((St p b c w).regs r)).length + e) =
      cellB ((blk p b (St p b c w)).regs r) e := by
  rw [st_succ]
  exact cell_end_hi p b _ r e

/-- A cell below beta_w after block w is the cell after the last earlier toucher of its segment. -/
theorem out_lo (p : List Ins) (b : Nat) (c : Cfg) (r s w w' i : Nat) (hi : i < s * b + b)
    (hlo : i < (bot b ((St p b c w).regs r)).length) (hw : lastB (touchS p b c r s) w = some w') :
    cellB ((St p b c (w + 1)).regs r) i = cellB ((St p b c (w' + 1)).regs r) i := by
  rw [st_succ, cell_end_lo p b _ r i hlo]
  exact (seg_after p b c r s w w' hw i hi).symm

/-- A cell below beta_w with no earlier toucher of its segment is the initial cell. -/
theorem out_lo0 (p : List Ins) (b : Nat) (c : Cfg) (r s w i : Nat) (hi : i < s * b + b)
    (hlo : i < (bot b ((St p b c w).regs r)).length) (hw : lastB (touchS p b c r s) w = none) :
    cellB ((St p b c (w + 1)).regs r) i = cellB (c.regs r) i := by
  rw [st_succ, cell_end_lo p b _ r i hlo]
  exact (seg_initS p b c r s w hw i hi).symm

end Found.Pnp704

#print axioms Found.Pnp704.out_hi
#print axioms Found.Pnp704.out_lo
#print axioms Found.Pnp704.out_lo0
