/-
  T330 piece 1794. found/Pnp1794 -- the goal value in the self-reproducing form (route (a)-2,
  PNP_MAP note 91 progress 450, completeness step H9d1e3): the goal check gives the table value of a
  node as F2 on the values read through the covering list w (goal_qcT, Pnp1792). When every entry of
  w carries the table value (hw) and w covers the predecessors off J (CovW), the read values are the
  table values (look_vw, from vw_tv of Pnp1479); when the claims pass their checks (LCk) the claimed
  predecessors are the predecessors of the skeleton (prP_eq, Pnp1287). So the node satisfies the
  hypothesis of tab_true (Pnp1793): G (j + 1) = F2 H (j + 1) (look G (prH sz k H (j + 1))) (self_rep).

  look_vw, self_rep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1793
import found.Pnp1479
import found.Pnp1287

namespace Found.Pnp1794

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp752 (V2)
open Found.Pnp690 (look look_congr)
open Found.Pnp741 (prH)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)

theorem look_vw (d : V2) (pr : Nat -> List Nat) (J : Nat -> Bool) (G : Nat -> V2) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = G e.1) (i : Nat) (hc : CovW pr J w i) :
    look (vw d J G w) (pr i) = look G (pr i) :=
  look_congr _ _ (pr i) (fun u hu => Found.Pnp1479.vw_tv d J G w hw u (by
    cases hJ : J u with
    | true => exact Or.inl rfl
    | false => exact Or.inr (hc u hu hJ)))

theorem self_rep (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (G : Nat -> V2) (w : List (Prod Nat V2))
    (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (hall : forall j r e w', r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hw : forall e, e ∈ w -> e.2 = G e.1) (i : Nat) (hc : CovW (prP k C) J w i)
    (hg : G i = F2 mw xw p b sz c k H i (look (vw d J G w) (prP k C i))) :
    G i = F2 mw xw p b sz c k H i (look G (prH sz k H i)) := by
  rw [hg, look_vw d (prP k C) J G w hw i hc, Found.Pnp1287.prP_eq sz k H C hall i]

end Found.Pnp1794

#print axioms Found.Pnp1794.look_vw
#print axioms Found.Pnp1794.self_rep
