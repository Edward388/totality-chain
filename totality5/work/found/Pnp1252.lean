/-
  T330 piece 1252. found/Pnp1252 -- (Pnp734 for the short-read machine of Pnp1237) the low cells of a node read off the previous toucher's value
  (route (a)-2, step (iv): the local rule reads predecessor values, not whole stacks).

  For block w, register r and a cell i with lowS w <= i < beta_w (the part of the segment
  s = segI beta_w below the window), let w' be the last block before w that touched s. Then i lies
  in the range of the value of w' (i = lowS w' + e with lowS w' + e < endH w') and the cell after w
  is entry e of nodeV w' (rd_low). The range bound holds because the cell exists after w (it lies
  below beta_w), and cells of s are not rewritten between w' and w.
    * nthO_none, nthO_some, bot_le, cell_some, rd_low.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1251
import found.Pnp1246
import found.Pnp734

namespace Found.Pnp1252

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp734 (nthO_none nthO_some bot_le cell_some)

open Found.Pnp20 (Cfg)
open Found.Pnp671 (bot top top_bot)
open Found.Pnp672 (cellB nthO revL len_revL)
open Found.Pnp692 (lastB)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1245 (seg_after)
open Found.Pnp1246 (out_lo)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp1249 (beta)
open Found.Pnp731 (nthC)
open Found.Pnp1251 (lowS)
open Found.Pnp1251 (endH)
open Found.Pnp1251 (nodeV)
open Found.Pnp1251 (nodeV_read)
open Found.Pnp1251 (cover_lo)
open Found.Pnp732 (le_ex2)

/-- A low cell of a node is an entry of the previous toucher's value. -/
theorem rd_low (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (r w w' i : Nat)
    (hlo : lowS mw xw p b sz c r w <= i) (hi : i < beta mw xw p b sz c r w)
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = some w') :
    Exists fun e => lowS mw xw p b sz c r w' + e = i /\
      cellB ((St mw xw p b c (w + 1)).regs r) i = nthC (nodeV mw xw p b sz c r w') e := by
  have sp := segI_spec sz hb (beta mw xw p b sz c r w)
  have his : i < segI sz (beta mw xw p b sz c r w) * sz + sz := Nat.lt_trans hi sp.2
  have e1 := out_lo mw xw p b sz hsz c r _ w w' i his hi hw
  have cl := cover_lo mw xw p b sz hb c r _ w w' hw
  obtain ⟨e, he⟩ := le_ex2 (lowS mw xw p b sz c r w') i (Nat.le_trans cl hlo)
  refine ⟨e, he.symm, ?_⟩
  have hlen : i < ((St mw xw p b c w).regs r).length := Nat.lt_of_lt_of_le hi (bot_le sz _)
  obtain ⟨x, hx⟩ := nthO_some (revL ((St mw xw p b c w).regs r)) i (by rw [len_revL]; exact hlen)
  have e2 := seg_after mw xw p b sz hsz c r _ w w' hw i his
  have hx' : cellB ((St mw xw p b c (w' + 1)).regs r) i = some x := by rw [e2]; exact hx
  have hend : lowS mw xw p b sz c r w' + e < endH mw xw p b sz c r w' := by
    rw [<- he]; exact cell_some _ i x hx'
  rw [e1, nodeV_read mw xw p b sz c r w' e hend, he]

end Found.Pnp1252

#print axioms Found.Pnp1252.rd_low
