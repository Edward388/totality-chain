/-
  T330 piece 1687. found/Pnp1687 -- the lower cells of the honest readout (route (a)-2, PNP_MAP note 91
  progress 336, completeness step H6q-2b): block w keeps the cells below its window (the register after
  it is the window result on bot sz of the register before, block_runS, Pnp1240), so a cell i below the
  window bottom beta_w is the same after the block (below_keep). If i lies in segment s and w' is the
  last block before w that touched segment s, the cell is entry e of the node value of w' with
  lowS_w' + e = i (rd_seg, Pnp1253). So with lowS_w' + k = lo', the first hypothesis of okCP_cells
  (Pnp1685) holds for the cells lo' + e < beta_w of segment s (h1_of).

  below_keep, h1_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1253
import found.Pnp1249
import found.Pnp1668
import found.Pnp101

namespace Found.Pnp1687

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp672 (cellB)
open Found.Pnp671 (bot)
open Found.Pnp692 (lastB)
open Found.Pnp731 (nthC)
open Found.Pnp1244 (St st_succ)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS nodeV)

/-- A block keeps the cells below its window. -/
theorem below_keep (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg)
    (r w i : Nat) (hi : i < beta mw xw p b sz c r w) :
    cellB ((St mw xw p b c (w + 1)).regs r) i = cellB (bot sz ((St mw xw p b c w).regs r)) i := by
  rw [st_succ, (Found.Pnp1240.block_runS mw xw p b sz hsz (St mw xw p b c w)).2 r]
  exact Found.Pnp672.cell_app _ _ i hi

/-- The lower cells agree with the source node value. -/
theorem h1_of (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r s w w' lo' n k : Nat)
    (hw : lastB (touchS mw xw p b sz c r s) w = some w')
    (hk : lowS mw xw p b sz c r w' + k = lo')
    (hs1 : s * sz <= lo') (hs2 : lo' + n <= s * sz + sz) (hn : lo' + n <= beta mw xw p b sz c r w) :
    forall e, e < n -> cellB ((St mw xw p b c (w + 1)).regs r) (lo' + e) = nthC (nodeV mw xw p b sz c r w') (k + e) := by
  intro e he
  have hlt : lo' + e < lo' + n := Nat.add_lt_add_left he lo'
  have hb' : lo' + e < beta mw xw p b sz c r w := Nat.lt_of_lt_of_le hlt hn
  rw [below_keep mw xw p b sz hsz c r w _ hb']
  have hlen : lo' + e < ((St mw xw p b c w).regs r).length :=
    Nat.lt_of_lt_of_le hb' (Found.Pnp1668.bot_le sz _)
  obtain ⟨e', he', hc⟩ := Found.Pnp1253.rd_seg mw xw p b sz hsz hb c r s w w' (lo' + e)
    (Nat.le_trans hs1 (Nat.le_add_right _ _)) (Nat.lt_of_lt_of_le hlt hs2) hlen hw
  have ee : e' = k + e := by
    apply Found.Pnp101.add_cancel_l_eq (x := lowS mw xw p b sz c r w')
    rw [he', <- hk, Nat.add_assoc]
  rw [<- ee, <- hc]
  have q := Found.Pnp672.cell_app (Found.Pnp671.top sz ((St mw xw p b c w).regs r)) (bot sz ((St mw xw p b c w).regs r)) _ hb'
  rw [Found.Pnp671.top_bot] at q
  exact q.symm

end Found.Pnp1687

#print axioms Found.Pnp1687.below_keep
#print axioms Found.Pnp1687.h1_of
