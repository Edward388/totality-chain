/-
  T330 piece 735. found/Pnp735 -- every cell at the start of a block read off one predecessor value
  (route (a)-2, step (iv): the input of the block map from node values).

  For a cell i of segment s (s b <= i < s b + b) that exists at the start of block w: if w' is the
  last block before w that touched s, then i = lowS w' + e lies in the range of nodeV w' and the
  cell is entry e of it (rd_seg); if no block before w touched s, the cell is the initial cell
  (rd_seg0). With s = segI beta_w and segI beta_w + 1 (Pnp713.win_seg) this gives the window
  [beta_w, h_w) that the block map of w reads, from at most two predecessor values per register.
    * rd_seg, rd_seg0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp734

namespace Found.Pnp735

open Found.Pnp20 (Ins Cfg)
open Found.Pnp672 (cellB revL len_revL)
open Found.Pnp692 (lastB)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS seg_after seg_initS)
open Found.Pnp731 (nthC)
open Found.Pnp732 (lowS endH nodeV nodeV_read cover_lo le_ex2)
open Found.Pnp734 (nthO_some cell_some)

theorem rd_seg (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (r s w w' i : Nat)
    (hi1 : s * b <= i) (hi2 : i < s * b + b) (hlen : i < ((St p b c w).regs r).length)
    (hw : lastB (touchS p b c r s) w = some w') :
    Exists fun e => lowS p b c r w' + e = i /\ cellB ((St p b c w).regs r) i = nthC (nodeV p b c r w') e := by
  have cl := cover_lo p b hb c r s w w' hw
  obtain ⟨e, he⟩ := le_ex2 (lowS p b c r w') i (Nat.le_trans cl hi1)
  refine ⟨e, he.symm, ?_⟩
  obtain ⟨x, hx⟩ := nthO_some (revL ((St p b c w).regs r)) i (by rw [len_revL]; exact hlen)
  have e2 := seg_after p b c r s w w' hw i hi2
  have hx' : cellB ((St p b c (w' + 1)).regs r) i = some x := by rw [e2]; exact hx
  have hend : lowS p b c r w' + e < endH p b c r w' := by
    rw [<- he]; exact cell_some _ i x hx'
  rw [<- e2, nodeV_read p b c r w' e hend, he]

theorem rd_seg0 (p : List Ins) (b : Nat) (c : Cfg) (r s w i : Nat) (hi2 : i < s * b + b)
    (hw : lastB (touchS p b c r s) w = none) :
    cellB ((St p b c w).regs r) i = cellB (c.regs r) i :=
  (seg_initS p b c r s w hw i hi2).symm

end Found.Pnp735

#print axioms Found.Pnp735.rd_seg
#print axioms Found.Pnp735.rd_seg0
