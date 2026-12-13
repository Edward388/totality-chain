/-
  T330 piece 1251. found/Pnp1251 -- (Pnp732 for the short-read machine of Pnp1237) the value of a block node and what it covers (route (a)-2,
  step (iv)).

  For block w and register r let lowS be the start of the segment of the window bottom
  (segI beta_w * b) and endH the height after the block. nodeV w r lists the cells lowS, ...,
  endH - 1 after block w (Pnp731.cellsL). Every cell in that range is read off the list
  (nodeV_read). The cells of the segment s = segI beta_w below beta_w are not rewritten by w; they
  come from w', the last earlier block that touched s (Pnp704.out_lo), and w' starts its own list at
  or below them (cover_lo: lowS w' <= s b), so the local rule of w reads them from nodeV w'.
    * lowS, endH, nodeV; le_ex2, sub_ss, add_sub_l, nodeV_read, seg_le, cover_lo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp731
import found.Pnp1250
import found.Pnp732

namespace Found.Pnp1251

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp732 (le_ex2 sub_ss add_sub_l seg_le)

open Found.Pnp20 (Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp713 (mul_step)
open Found.Pnp1249 (beta)
open Found.Pnp1250 (touch_lt)
open Found.Pnp731 (cellsL nthC cellsL_nth)

def lowS (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r w : Nat) : Nat := segI sz (beta mw xw p b sz c r w) * sz

def endH (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b _sz : Nat) (c : Cfg) (r w : Nat) : Nat := ((St mw xw p b c (w + 1)).regs r).length

/-- The cells from lowS to endH after block w. -/
def nodeV (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r w : Nat) : List (Option Bool) :=
  cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w) (endH mw xw p b sz c r w - lowS mw xw p b sz c r w)

/-- Cells in the range of the node are read off its value. -/
theorem nodeV_read (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r w e : Nat)
    (h : lowS mw xw p b sz c r w + e < endH mw xw p b sz c r w) :
    nthC (nodeV mw xw p b sz c r w) e = cellB ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w + e) := by
  refine cellsL_nth _ _ _ e ?_
  obtain ⟨d, hd⟩ := le_ex2 (lowS mw xw p b sz c r w + e + 1) (endH mw xw p b sz c r w) (Nat.succ_le_of_lt h)
  show e < endH mw xw p b sz c r w - lowS mw xw p b sz c r w
  rw [hd, Nat.add_assoc, Nat.add_assoc, add_sub_l, <- Nat.add_assoc]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self e) (Nat.le_add_right _ d)

/-- The previous toucher of segment s starts its value at or below s sz. -/
theorem cover_lo (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hb : 1 <= sz) (c : Cfg) (r s w w' : Nat)
    (hw : lastB (touchS mw xw p b sz c r s) w = some w') : lowS mw xw p b sz c r w' <= s * sz := by
  have t := touch_lt mw xw p b sz c r s w' (lastB_some _ w w' hw).2
  exact Nat.mul_le_mul_right sz (seg_le sz hb _ s t)

end Found.Pnp1251

#print axioms Found.Pnp1251.nodeV_read
#print axioms Found.Pnp1251.cover_lo
