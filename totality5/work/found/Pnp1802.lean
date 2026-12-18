/-
  T330 piece 1802. found/Pnp1802 -- the claim predicate on the true skeleton (route (a)-2, PNP_MAP
  note 91 progress 458, completeness step H9d1e11): the claim of register r, slot e, at block w is
  about the predicate tp sz H r e w (Pnp1287): which blocks touch segment segI (window bottom of r at
  w) + e by the skeleton H. When H is the true skeleton at w and below n, the window bottom is beta
  (nthP_skL) and touching by the skeleton is touching by the run (touchH_true, Pnp1254), so the last
  block before n for tp is the last block before n that touched that segment of the run (tp_last).
  This is the form of the hypothesis hw of okOC_true and okOC_none (Pnp1799) for e = 0 and n = w.

  tp_last.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1287
import found.Pnp1254

namespace Found.Pnp1802

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP nthP_skL)
open Found.Pnp1254 (skT)
open Found.Pnp1287 (tp)

theorem tp_last (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k r e w n : Nat) (hr : r < k)
    (H : Nat -> List (Prod Nat Nat)) (hw : H w = skT mw xw p b sz c k w)
    (hH : forall m, m < n -> H m = skT mw xw p b sz c k m) :
    lastB (tp sz H r e w) n =
      lastB (Found.Pnp1245.touchS mw xw p b sz c r (segI sz (Found.Pnp1249.beta mw xw p b sz c r w) + e)) n := by
  apply Found.Pnp740.lastB_congr
  intro m hm
  have e1 : (nthP (H w) r).1 = Found.Pnp1249.beta mw xw p b sz c r w := by
    rw [hw, show skT mw xw p b sz c k w = Found.Pnp740.skL _ k from rfl, nthP_skL _ k r hr]
  show Found.Pnp740.touchH sz H r (segI sz (nthP (H w) r).1 + e) m = _
  rw [e1]
  show (!(Nat.ble ((segI sz (Found.Pnp1249.beta mw xw p b sz c r w) + e) * sz + sz) (nthP (H m) r).1)) = _
  rw [hH m hm]
  exact Found.Pnp1254.touchH_true mw xw p b sz c k r _ m hr

end Found.Pnp1802

#print axioms Found.Pnp1802.tp_last
