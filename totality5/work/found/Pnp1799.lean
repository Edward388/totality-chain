/-
  T330 piece 1799. found/Pnp1799 -- the readout check of an item from true node cells (route (a)-2,
  PNP_MAP note 91 progress 455, completeness step H9d1e8): when the own cells of the item's node w
  decode to the true node value of w and the claimed source cells decode to the true node value of the
  last block w' that touched the window segment, with the readout fields n and k as in readout_true
  (Pnp1688), the readout check okOC of the item passes on the window result u (okOC_true: readout_true
  with no padding, app_nil0, and okOC_val of Pnp1797). When no block touched the segment the field n
  is 0 and the comparison does not look at the source list (okCP_zero), so the check passes against
  any valid source cells, in particular the zero cells of node 0 (okOC_none, from readout_none,
  Pnp1689).

  okCP_zero, okOC_true, okOC_none.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1797
import found.Pnp1798
import found.Pnp1701
import found.Pnp1689

namespace Found.Pnp1799

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp671 (bot)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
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

theorem okCP_zero (l1 l2 Lc : List (Option Bool)) (u : List Bool) : okCP 0 l1 Lc u = okCP 0 l2 Lc u := rfl

theorem okOC_true (xs : List (List Bool)) (k pos wd W : Nat) (psC ps jv s0 : List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r w w' n kk : Nat) (u : List Bool)
    (h0 : fixC (rdL xs k (binV (rA psC jv)) W []) = some s0)
    (vl : validB (lstC xs k W psC ps jv) = true) (vo : validB (ownO xs k W ps jv) = true)
    (hsrc : decC (lstC xs k W psC ps jv) = nodeV mw xw p b sz c r w')
    (hown : decC (ownO xs k W ps jv) = nodeV mw xw p b sz c r w)
    (hf1 : binV (fldA xs k pos wd 1) = n) (hf0 : binV (fldA xs k pos wd 0) = kk)
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hn : lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w)
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = some w')
    (hk : lowS mw xw p b sz c r w' + kk = lowS mw xw p b sz c r w) :
    Found.Pnp1361.okOC xs k pos wd W psC ps jv u = true := by
  apply Found.Pnp1797.okOC_val xs k pos wd W psC ps jv u s0 h0 vl vo
  rw [hf1, hf0, hsrc, hown, <- Found.Pnp1479.app_nil0 (nodeV mw xw p b sz c r w)]
  exact Found.Pnp1688.readout_true mw xw p b sz hsz hb c r w w' n kk 0 u hR hn hw hk

theorem okOC_none (xs : List (List Bool)) (k pos wd W : Nat) (psC ps jv s0 : List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r w : Nat) (u : List Bool) (hc : c.regs r = [])
    (h0 : fixC (rdL xs k (binV (rA psC jv)) W []) = some s0)
    (vl : validB (lstC xs k W psC ps jv) = true) (vo : validB (ownO xs k W ps jv) = true)
    (hown : decC (ownO xs k W ps jv) = nodeV mw xw p b sz c r w)
    (hf1 : binV (fldA xs k pos wd 1) = 0)
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = none) :
    Found.Pnp1361.okOC xs k pos wd W psC ps jv u = true := by
  apply Found.Pnp1797.okOC_val xs k pos wd W psC ps jv u s0 h0 vl vo
  rw [hf1, hown, okCP_zero _ (dropC 0 []), <- Found.Pnp1479.app_nil0 (nodeV mw xw p b sz c r w)]
  exact Found.Pnp1689.readout_none mw xw p b sz hsz hb c r w 0 0 u hc hR hw

end Found.Pnp1799

#print axioms Found.Pnp1799.okCP_zero
#print axioms Found.Pnp1799.okOC_true
#print axioms Found.Pnp1799.okOC_none
