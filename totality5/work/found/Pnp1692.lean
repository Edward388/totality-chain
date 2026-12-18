/-
  T330 piece 1692. found/Pnp1692 -- the honest readout fields of the true run (route (a)-2, PNP_MAP
  note 91 progress 341, completeness step H6r-1): the two readout fields of register r hold the skip
  count k and the cell count n in binary of width W (bitsW, Pnp1385). With k, n < 2^W their values are
  k and n, so the readout condition of honI_item2 (Pnp1691) becomes readout_true (Pnp1688) when the
  window segment has a source (fld_true) and readout_none (Pnp1689) when it has none, with n = 0
  (fld_none).

  fld_true, fld_none.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1689
import found.Pnp1385

namespace Found.Pnp1692

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp671 (bot)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS nodeV)
open Found.Pnp1318 (dropC)
open Found.Pnp1346 (nN appO okCP)
open Found.Pnp1385 (bitsW binV_bitsW)

theorem fld_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r w w' n k k' W : Nat) (u : List Bool) (hnW : n < pw 2 W) (hkW : k < pw 2 W)
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hn : lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w)
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = some w')
    (hk : lowS mw xw p b sz c r w' + k = lowS mw xw p b sz c r w) :
    okCP (binV (bitsW W n)) (dropC (binV (bitsW W k)) (nodeV mw xw p b sz c r w'))
      (appO (nodeV mw xw p b sz c r w) (nN k')) u = true := by
  rw [binV_bitsW W n hnW, binV_bitsW W k hkW]
  exact Found.Pnp1688.readout_true mw xw p b sz hsz hb c r w w' n k k' u hR hn hw hk

theorem fld_none (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r w k k' W : Nat) (u : List Bool) (hkW : k < pw 2 W) (hW : 0 < pw 2 W) (h0 : c.regs r = [])
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = none) :
    okCP (binV (bitsW W 0)) (dropC (binV (bitsW W k)) []) (appO (nodeV mw xw p b sz c r w) (nN k')) u = true := by
  rw [binV_bitsW W 0 hW, binV_bitsW W k hkW]
  exact Found.Pnp1689.readout_none mw xw p b sz hsz hb c r w k k' u h0 hR hw

end Found.Pnp1692

#print axioms Found.Pnp1692.fld_true
#print axioms Found.Pnp1692.fld_none
