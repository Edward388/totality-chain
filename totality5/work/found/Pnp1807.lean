/-
  T330 piece 1807. found/Pnp1807 -- the item readout from the table fact of its node (route (a)-2,
  PNP_MAP note 91 progress 464, completeness step H9d1e12e): the strict readout okOS that the goal
  check of block w runs passes only when the claim cell decodes (ok_fix), the claimed source cells are
  valid (ok_lst) and the own cells are valid (ok_valid, Pnp1791). TabS collects what the goal check of
  w leaves about register r of node w at the node bits jv, for the length and offset fields n and kk:
  claim decodes, both cell lists valid, own cells decode to the true node value, lowS + n = beta and the
  compared source range holds the true cells (Pnp1806). An item for block w whose readout fields are
  n and kk then passes its readout check on the window result u (okOC_tab, from okOC_src of
  Pnp1803).

  ok_fix, ok_lst, TabS, okOC_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1806
import found.Pnp1791

namespace Found.Pnp1807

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
open Found.Pnp1338 (decC validB)
open Found.Pnp1339 (fldA)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC optB)

theorem opt_some : forall o : Option (List Bool), optB o = true -> Exists fun s => o = some s
  | some s, _ => ⟨s, rfl⟩
  | none, h => Bool.noConfusion h

theorem ok_fix (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u : List Bool)
    (h : Found.Pnp1498.okOS xs k pos w W psC ps jv u = true) :
    Exists fun s0 => fixC (rdL xs k (binV (rA psC jv)) W []) = some s0 :=
  opt_some _ (Found.Pnp1791.and_l _ _ (Found.Pnp1791.and_l _ _ (Found.Pnp1791.and_l _ _ h)))

theorem ok_lst (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u : List Bool)
    (h : Found.Pnp1498.okOS xs k pos w W psC ps jv u = true) : validB (lstC xs k W psC ps jv) = true :=
  Found.Pnp1791.and_r _ _ (Found.Pnp1791.and_l _ _ (Found.Pnp1791.and_l _ _ h))

/-- What the goal check of block w leaves about register r of node w. -/
def TabS (xs : List (List Bool)) (k W : Nat) (psC ps jv : List Bool) (mw : Nat) (xw : List (List Bool))
    (p : List IIns) (b sz : Nat) (c : Cfg) (r w n kk : Nat) : Prop :=
  (Exists fun s0 => fixC (rdL xs k (binV (rA psC jv)) W []) = some s0) /\
  validB (lstC xs k W psC ps jv) = true /\ validB (ownO xs k W ps jv) = true /\
  decC (ownO xs k W ps jv) = nodeV mw xw p b sz c r w /\
  lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w /\
  (forall e, e < n -> cellB ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w + e) =
    nthC (decC (lstC xs k W psC ps jv)) (kk + e))

theorem okOC_tab (xs : List (List Bool)) (k pos wd W : Nat) (psC ps jv : List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r w n kk : Nat) (u : List Bool)
    (hT : TabS xs k W psC ps jv mw xw p b sz c r w n kk)
    (hf1 : binV (fldA xs k pos wd 1) = n) (hf0 : binV (fldA xs k pos wd 0) = kk)
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r)) :
    Found.Pnp1361.okOC xs k pos wd W psC ps jv u = true := by
  obtain ⟨⟨s0, h0⟩, vl, vo, hown, hn, h1⟩ := hT
  exact Found.Pnp1803.okOC_src xs k pos wd W psC ps jv s0 mw xw p b sz c r w n kk u h0 vl vo hown hf1 hf0 hR hn h1

end Found.Pnp1807

#print axioms Found.Pnp1807.opt_some
#print axioms Found.Pnp1807.ok_fix
#print axioms Found.Pnp1807.ok_lst
#print axioms Found.Pnp1807.okOC_tab
