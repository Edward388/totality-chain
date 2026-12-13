/-
  T330 piece 1253. found/Pnp1253 -- (Pnp735 for the short-read machine of Pnp1237) every cell at the start of a block read off one predecessor value
  (route (a)-2, step (iv): the input of the block map from node values).

  For a cell i of segment s (s b <= i < s b + b) that exists at the start of block w: if w' is the
  last block before w that touched s, then i = lowS w' + e lies in the range of nodeV w' and the
  cell is entry e of it (rd_seg); if no block before w touched s, the cell is the initial cell
  (rd_seg0). With s = segI beta_w and segI beta_w + 1 (Pnp713.win_seg) this gives the window
  [beta_w, h_w) that the block map of w reads, from at most two predecessor values per register.
    * rd_seg, rd_seg0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1252

namespace Found.Pnp1253

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp20 (Cfg)
open Found.Pnp672 (cellB revL len_revL)
open Found.Pnp692 (lastB)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1245 (seg_after)
open Found.Pnp1245 (seg_initS)
open Found.Pnp731 (nthC)
open Found.Pnp1251 (lowS)
open Found.Pnp1251 (endH)
open Found.Pnp1251 (nodeV)
open Found.Pnp1251 (nodeV_read)
open Found.Pnp1251 (cover_lo)
open Found.Pnp732 (le_ex2)
open Found.Pnp734 (nthO_some)
open Found.Pnp734 (cell_some)

theorem rd_seg (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (r s w w' i : Nat)
    (hi1 : s * sz <= i) (hi2 : i < s * sz + sz) (hlen : i < ((St mw xw p b c w).regs r).length)
    (hw : lastB (touchS mw xw p b sz c r s) w = some w') :
    Exists fun e => lowS mw xw p b sz c r w' + e = i /\ cellB ((St mw xw p b c w).regs r) i = nthC (nodeV mw xw p b sz c r w') e := by
  have cl := cover_lo mw xw p b sz hb c r s w w' hw
  obtain ⟨e, he⟩ := le_ex2 (lowS mw xw p b sz c r w') i (Nat.le_trans cl hi1)
  refine ⟨e, he.symm, ?_⟩
  obtain ⟨x, hx⟩ := nthO_some (revL ((St mw xw p b c w).regs r)) i (by rw [len_revL]; exact hlen)
  have e2 := seg_after mw xw p b sz hsz c r s w w' hw i hi2
  have hx' : cellB ((St mw xw p b c (w' + 1)).regs r) i = some x := by rw [e2]; exact hx
  have hend : lowS mw xw p b sz c r w' + e < endH mw xw p b sz c r w' := by
    rw [<- he]; exact cell_some _ i x hx'
  rw [<- e2, nodeV_read mw xw p b sz c r w' e hend, he]

theorem rd_seg0 (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (r s w i : Nat) (hi2 : i < s * sz + sz)
    (hw : lastB (touchS mw xw p b sz c r s) w = none) :
    cellB ((St mw xw p b c w).regs r) i = cellB (c.regs r) i :=
  (seg_initS mw xw p b sz hsz c r s w hw i hi2).symm

end Found.Pnp1253

#print axioms Found.Pnp1253.rd_seg
#print axioms Found.Pnp1253.rd_seg0
