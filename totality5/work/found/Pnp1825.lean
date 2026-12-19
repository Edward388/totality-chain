/-
  T330 piece 1825. found/Pnp1825 -- the claim check on the table skeleton is the claim check on the run
  (route (a)-2, PNP_MAP note 91 progress 482, completeness step H9d1e25-2): the universal claim check of
  the checker gives LCk for the predicate tp sz H r e w of the table skeleton H (Pnp1287), while the
  record hypothesis built by honI_hr (Pnp1824) asks for LCk of the run predicate touchS ... (segI (beta)
  + e). LCk for all w' is the statement lastB p w = clm fl u (lck_iff, Pnp1286), and when H is the true
  skeleton at w and below, the two lastB agree (tp_last, Pnp1802); so the check transfers (lck_true).

  lck_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1802
import found.Pnp1286

namespace Found.Pnp1825

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp707 (segI)
open Found.Pnp1254 (skT)
open Found.Pnp1287 (tp)
open Found.Pnp1286 (LCk lck_iff)

theorem lck_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k r e w : Nat)
    (hr : r < k) (H : Nat -> List (Prod Nat Nat)) (hw : H w = skT mw xw p b sz c k w)
    (hH : forall m, m < w -> H m = skT mw xw p b sz c k m) (fl : Bool) (u : Nat)
    (h : forall w', LCk (tp sz H r e w) w fl u w') :
    forall w', LCk (Found.Pnp1245.touchS mw xw p b sz c r (segI sz (Found.Pnp1249.beta mw xw p b sz c r w) + e))
      w fl u w' :=
  (lck_iff _ w fl u).mpr
    ((Found.Pnp1802.tp_last mw xw p b sz c k r e w w hr H hw hH).symm.trans ((lck_iff _ w fl u).mp h))

end Found.Pnp1825

#print axioms Found.Pnp1825.lck_true
