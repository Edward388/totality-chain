/-
  T330 piece 1689. found/Pnp1689 -- the honest readout when the window segment has no source (route
  (a)-2, PNP_MAP note 91 progress 338, completeness step H6q-4): a claim with the flag off reads node 0
  (fixC, Pnp1357), whose list is empty. When the registers start empty and no block before w touched
  the segment hi of the window bottom, no cell of segment hi lies below the window bottom (cells of
  an untouched segment are the initial cells, rd_seg0 Pnp1253, which are none), so beta_w = lowS_w
  (none_low). Then the readout check accepts with n = 0 against the empty source list (readout_none,
  from okCP_cells Pnp1685 and h2_of Pnp1686).

  nthO_lt, cell_lt, none_low, readout_none.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1688

namespace Found.Pnp1689

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp671 (bot)
open Found.Pnp672 (revL nthO cellB len_revL)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS nodeV)
open Found.Pnp1318 (dropC)
open Found.Pnp1346 (nN appO okCP)

theorem nthO_lt : forall (l : List Bool) (i : Nat), i < l.length -> Not (nthO l i = none)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => fun e => by cases e
  | _ :: l, i + 1, h => nthO_lt l i (Nat.lt_of_succ_lt_succ h)

theorem cell_lt (u : List Bool) (i : Nat) (h : i < u.length) : Not (cellB u i = none) :=
  nthO_lt (revL u) i (by rw [len_revL]; exact h)

/-- An untouched segment of an empty start has no cell below the window. -/
theorem none_low (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r w : Nat) (h0 : c.regs r = [])
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = none) :
    lowS mw xw p b sz c r w = beta mw xw p b sz c r w := by
  have sp := segI_spec sz hb (beta mw xw p b sz c r w)
  cases Nat.lt_or_ge (lowS mw xw p b sz c r w) (beta mw xw p b sz c r w) with
  | inr g => exact Nat.le_antisymm sp.1 g
  | inl l =>
    exfalso
    have hlen : lowS mw xw p b sz c r w < ((St mw xw p b c w).regs r).length :=
      Nat.lt_of_lt_of_le l (Found.Pnp1668.bot_le sz _)
    have q := Found.Pnp1253.rd_seg0 mw xw p b sz hsz c r _ w (lowS mw xw p b sz c r w)
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) (Nat.le_refl _)) hw
    rw [h0] at q
    exact cell_lt _ _ hlen q

/-- The honest readout passes when the window segment has no source. -/
theorem readout_none (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r w k k' : Nat) (u : List Bool) (h0 : c.regs r = [])
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = none) :
    okCP 0 (dropC k []) (appO (nodeV mw xw p b sz c r w) (nN k')) u = true := by
  have hl : lowS mw xw p b sz c r w + 0 = (bot sz ((St mw xw p b c w).regs r)).length :=
    none_low mw xw p b sz hsz hb c r w h0 hw
  have e : nodeV mw xw p b sz c r w =
      Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w) (0 + u.length) := by
    show Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w)
      (((St mw xw p b c (w + 1)).regs r).length - lowS mw xw p b sz c r w) = _
    have q := Found.Pnp1688.len_node u (bot sz ((St mw xw p b c w).regs r)) _ 0 hl
    rw [<- hR] at q
    rw [q]
  rw [e]
  apply Found.Pnp1685.okCP_cells
  · intro e' he'; exact absurd he' (Nat.not_lt_zero _)
  · intro e' he'
    rw [hR]
    exact Found.Pnp1686.h2_of u _ _ 0 hl e' he'

end Found.Pnp1689

#print axioms Found.Pnp1689.nthO_lt
#print axioms Found.Pnp1689.cell_lt
#print axioms Found.Pnp1689.none_low
#print axioms Found.Pnp1689.readout_none
