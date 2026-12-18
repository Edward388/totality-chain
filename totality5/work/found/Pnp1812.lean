/-
  T330 piece 1812. found/Pnp1812 -- the honest table fact and the item readout (route (a)-2, PNP_MAP
  note 91 progress 469, completeness step H9d1e15): TabH is the table fact the induction carries for
  node w: for every register r < K, TabS (Pnp1807) at the node bits of w with some length field and
  the honest offset kk r w (Pnp1713), as the goal check of w leaves it when z is the honest string at
  w (tab_hon, Pnp1811). An item of block w whose offset field is bitsW W (kk r w) and whose length
  field meets the window bottom then passes its readout check for register r on the window result of
  the block (item_ok: tab_move of Pnp1810 and okOC_tab of Pnp1807).

  TabH, item_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1811

namespace Found.Pnp1812

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp671 (bot)
open Found.Pnp1179 (pw)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS)
open Found.Pnp1339 (fldA)
open Found.Pnp1385 (bitsW binV_bitsW)
open Found.Pnp1807 (TabS)

/-- The table fact of node w at the honest offsets, for all registers below K. -/
def TabH (xs : List (List Bool)) (k W K : Nat) (psC Ps : Nat -> List Bool) (jv : List Bool) (mw : Nat)
    (xw : List (List Bool)) (p : List IIns) (b s : Nat) (c : Cfg) (w : Nat) : Prop :=
  forall r, r < K -> Exists fun n => TabS xs k W (psC r) (Ps r) jv mw xw p b (pw 2 s) c r w n
    (Found.Pnp1713.kk mw xw p b s c r w)

theorem item_ok (xs : List (List Bool)) (k W K : Nat) (psC Ps : Nat -> List Bool) (jv : List Bool) (mw : Nat)
    (xw : List (List Bool)) (p : List IIns) (b s : Nat) (c : Cfg) (w r pos wd : Nat) (hr : r < K) (u : List Bool)
    (hT : TabH xs k W K psC Ps jv mw xw p b s c w)
    (hf0 : fldA xs k pos wd 0 = bitsW W (Found.Pnp1713.kk mw xw p b s c r w))
    (hkv : Found.Pnp1713.kk mw xw p b s c r w < pw 2 W)
    (hn : lowS mw xw p b (pw 2 s) c r w + binV (fldA xs k pos wd 1) = beta mw xw p b (pw 2 s) c r w)
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot (pw 2 s) ((St mw xw p b c w).regs r)) :
    Found.Pnp1361.okOC xs k pos wd W (psC r) (Ps r) jv u = true := by
  obtain ⟨n, t⟩ := hT r hr
  have t' := Found.Pnp1810.tab_move xs k W (psC r) (Ps r) jv mw xw p b (pw 2 s) c r w n _ _ t hn
  apply Found.Pnp1807.okOC_tab xs k pos wd W (psC r) (Ps r) jv mw xw p b (pw 2 s) c r w _ _ u t' rfl
  rw [hf0, binV_bitsW W _ hkv]
  exact hR

end Found.Pnp1812

#print axioms Found.Pnp1812.item_ok
