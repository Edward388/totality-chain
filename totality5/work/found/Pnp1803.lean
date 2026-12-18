/-
  T330 piece 1803. found/Pnp1803 -- the readout check of an item from its compared source range
  (route (a)-2, PNP_MAP note 91 progress 460, completeness step H9d1e12a): the claimed source cells are
  a value table cell under a key of V bits, which no check validates as a whole; the comparison okCP
  only looks at the n cells from offset k (okCP_cells, Pnp1685). So the readout of block w passes as
  soon as those n source cells are the true cells of the register below the window (readout_src: the
  argument of readout_true, Pnp1688, with h1 given directly), and the readout check okOC of an item
  passes when its cells are valid, its own cells decode to the true node value and the compared range
  of its source cells holds the true cells (okOC_src, with okOC_val of Pnp1797).

  readout_src, okOC_src.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1688
import found.Pnp1797
import found.Pnp1799

namespace Found.Pnp1803

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp671 (bot)
open Found.Pnp672 (cellB)
open Found.Pnp731 (nthC)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS nodeV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC)
open Found.Pnp1338 (decC validB)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (nN appO okCP)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)

theorem readout_src (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (c : Cfg) (r w n k k' : Nat) (u : List Bool) (L0 : List (Option Bool))
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hn : lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w)
    (h1 : forall e, e < n -> cellB ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w + e) = nthC L0 (k + e)) :
    okCP n (dropC k L0) (appO (nodeV mw xw p b sz c r w) (nN k')) u = true := by
  have hl : lowS mw xw p b sz c r w + n = (bot sz ((St mw xw p b c w).regs r)).length := hn
  have e : nodeV mw xw p b sz c r w =
      Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w) (n + u.length) := by
    show Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w)
      (((St mw xw p b c (w + 1)).regs r).length - lowS mw xw p b sz c r w) = _
    have q := Found.Pnp1688.len_node u (bot sz ((St mw xw p b c w).regs r)) _ n hl
    rw [<- hR] at q
    rw [q]
  rw [e]
  apply Found.Pnp1685.okCP_cells
  · exact h1
  · intro e' he'
    rw [hR]
    exact Found.Pnp1686.h2_of u _ _ n hl e' he'

theorem okOC_src (xs : List (List Bool)) (k pos wd W : Nat) (psC ps jv s0 : List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (c : Cfg) (r w n kk : Nat) (u : List Bool)
    (h0 : fixC (rdL xs k (binV (rA psC jv)) W []) = some s0)
    (vl : validB (lstC xs k W psC ps jv) = true) (vo : validB (ownO xs k W ps jv) = true)
    (hown : decC (ownO xs k W ps jv) = nodeV mw xw p b sz c r w)
    (hf1 : binV (fldA xs k pos wd 1) = n) (hf0 : binV (fldA xs k pos wd 0) = kk)
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hn : lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w)
    (h1 : forall e, e < n -> cellB ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w + e) =
      nthC (decC (lstC xs k W psC ps jv)) (kk + e)) :
    Found.Pnp1361.okOC xs k pos wd W psC ps jv u = true := by
  apply Found.Pnp1797.okOC_val xs k pos wd W psC ps jv u s0 h0 vl vo
  rw [hf1, hf0, hown, <- Found.Pnp1479.app_nil0 (nodeV mw xw p b sz c r w)]
  exact readout_src mw xw p b sz c r w n kk 0 u _ hR hn h1

end Found.Pnp1803

#print axioms Found.Pnp1803.readout_src
#print axioms Found.Pnp1803.okOC_src
