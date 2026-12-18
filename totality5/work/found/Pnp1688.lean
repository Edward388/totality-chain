/-
  T330 piece 1688. found/Pnp1688 -- the honest readout of the true run (route (a)-2, PNP_MAP note 91
  progress 337, completeness step H6q-3): let block w of register r have window bottom beta_w in
  segment hi, lo' = lowS_w = hi sz, n = beta_w - lo', and let the register after the block be the window
  result u on bot sz of the register before. If w' is the last block before w that touched segment hi
  and lowS_w' + k = lo', the readout check okCP accepts the true node value of w (padded with none
  cells) against the true node value of w' and u (readout_true): okCP_cells (Pnp1685) with h1_of
  (Pnp1687) and h2_of (Pnp1686).

  len_node, readout_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1685
import found.Pnp1686
import found.Pnp1687
import found.Pnp1659
import found.Pnp1316

namespace Found.Pnp1688

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp671 (bot)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS nodeV)
open Found.Pnp1318 (dropC)
open Found.Pnp1346 (nN appO okCP)

theorem len_node (u s : List Bool) (lo' n : Nat) (h : lo' + n = s.length) : (u ++ s).length - lo' = n + u.length := by
  rw [Found.Pnp1659.len_app, <- h]
  have e : u.length + (lo' + n) = lo' + (n + u.length) := by lib_nat
  rw [e]
  exact Found.Pnp1316.add_sub_l lo' (n + u.length)

/-- The honest readout of the true run passes. -/
theorem readout_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r w w' n k k' : Nat) (u : List Bool)
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hn : lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w)
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = some w')
    (hk : lowS mw xw p b sz c r w' + k = lowS mw xw p b sz c r w) :
    okCP n (dropC k (nodeV mw xw p b sz c r w')) (appO (nodeV mw xw p b sz c r w) (nN k')) u = true := by
  have sp := segI_spec sz hb (beta mw xw p b sz c r w)
  have hl : lowS mw xw p b sz c r w + n = (bot sz ((St mw xw p b c w).regs r)).length := hn
  have e : nodeV mw xw p b sz c r w =
      Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w) (n + u.length) := by
    show Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w)
      (((St mw xw p b c (w + 1)).regs r).length - lowS mw xw p b sz c r w) = _
    have q := len_node u (bot sz ((St mw xw p b c w).regs r)) _ n hl
    rw [<- hR] at q
    rw [q]
  rw [e]
  apply Found.Pnp1685.okCP_cells
  · exact Found.Pnp1687.h1_of mw xw p b sz hsz hb c r _ w w' _ n k hw hk (Nat.le_refl _)
      (by rw [hn]; exact Nat.le_of_lt sp.2) (Nat.le_of_eq hn)
  · intro e' he'
    rw [hR]
    exact Found.Pnp1686.h2_of u _ _ n hl e' he'

end Found.Pnp1688

#print axioms Found.Pnp1688.len_node
#print axioms Found.Pnp1688.readout_true
