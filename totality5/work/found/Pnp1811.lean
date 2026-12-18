/-
  T330 piece 1811. found/Pnp1811 -- the table fact at the honest offset (route (a)-2, PNP_MAP note 91
  progress 468, completeness step H9d1e14): an honest item of block w carries the offset field
  bitsW W (kk r w) (kk, Pnp1713; the readout fields roL of item_ex, Pnp1724). The goal check of block w
  states its table fact TabS (Pnp1807) at the values binV of its own fields. When the z chosen for the
  goal block w carries the honest offset field (the soundness hypothesis is for every z, so z may be
  the honest string at w) and kk r w < 2^W, the offset value is kk r w (binV_bitsW, Pnp1385), and with
  tab_move (Pnp1810) the table fact holds at the item's length field n and the honest offset (tab_hon).

  tab_hon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1810
import found.Pnp1713

namespace Found.Pnp1811

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS)
open Found.Pnp1339 (fldA)
open Found.Pnp1385 (bitsW binV_bitsW)
open Found.Pnp1807 (TabS)

theorem tab_hon (xs : List (List Bool)) (k W : Nat) (psC ps jv : List Bool) (mw : Nat) (xw : List (List Bool))
    (p : List IIns) (b sz : Nat) (c : Cfg) (r w n pos wd kv : Nat)
    (hT : TabS xs k W psC ps jv mw xw p b sz c r w (binV (fldA xs k pos wd 1)) (binV (fldA xs k pos wd 0)))
    (hf0 : fldA xs k pos wd 0 = bitsW W kv) (hkv : kv < pw 2 W)
    (hn : lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w) :
    TabS xs k W psC ps jv mw xw p b sz c r w n kv := by
  rw [hf0, binV_bitsW W kv hkv] at hT
  exact Found.Pnp1810.tab_move xs k W psC ps jv mw xw p b sz c r w _ n kv hT hn

end Found.Pnp1811

#print axioms Found.Pnp1811.tab_hon
