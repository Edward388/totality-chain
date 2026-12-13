/-
  T330 piece 1246. found/Pnp1246 -- (Pnp704 for the short-read machine of Pnp1237) the output cells of a block node by recursion along a segment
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
import found.Pnp1245

namespace Found.Pnp1246

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp20 (Cfg)
open Found.Pnp671 (bot)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp1243 (cell_end_hi)
open Found.Pnp1243 (cell_end_lo)
open Found.Pnp1244 (St)
open Found.Pnp1244 (st_succ)
open Found.Pnp1245 (touchS)
open Found.Pnp1245 (seg_after)
open Found.Pnp1245 (seg_initS)

/-- A cell at or above beta_w after block w is a cell of the block map. -/
theorem out_hi (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (r w e : Nat) :
    cellB ((St mw xw p b c (w + 1)).regs r) ((bot sz ((St mw xw p b c w).regs r)).length + e) =
      cellB ((blkS mw xw p b sz (St mw xw p b c w)).regs r) e := by
  rw [st_succ]
  exact cell_end_hi mw xw p b sz hsz _ r e

/-- A cell below beta_w after block w is the cell after the last earlier toucher of its segment. -/
theorem out_lo (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (r s w w' i : Nat) (hi : i < s * sz + sz)
    (hlo : i < (bot sz ((St mw xw p b c w).regs r)).length) (hw : lastB (touchS mw xw p b sz c r s) w = some w') :
    cellB ((St mw xw p b c (w + 1)).regs r) i = cellB ((St mw xw p b c (w' + 1)).regs r) i := by
  rw [st_succ, cell_end_lo mw xw p b sz hsz _ r i hlo]
  exact (seg_after mw xw p b sz hsz c r s w w' hw i hi).symm

/-- A cell below beta_w with no earlier toucher of its segment is the initial cell. -/
theorem out_lo0 (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (r s w i : Nat) (hi : i < s * sz + sz)
    (hlo : i < (bot sz ((St mw xw p b c w).regs r)).length) (hw : lastB (touchS mw xw p b sz c r s) w = none) :
    cellB ((St mw xw p b c (w + 1)).regs r) i = cellB (c.regs r) i := by
  rw [st_succ, cell_end_lo mw xw p b sz hsz _ r i hlo]
  exact (seg_initS mw xw p b sz hsz c r s w hw i hi).symm

end Found.Pnp1246

#print axioms Found.Pnp1246.out_hi
#print axioms Found.Pnp1246.out_lo
#print axioms Found.Pnp1246.out_lo0
