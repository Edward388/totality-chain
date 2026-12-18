/-
  T330 piece 1798. found/Pnp1798 -- the cells of a node whose table value is true (route (a)-2,
  PNP_MAP note 91 progress 454, completeness step H9d1e7): the table value tv u (Pnp1479) is the pc
  cell, the list of decoded own output cells (tvF) and the skeleton; the true value v2 u (Pnp1261) is
  the pc after block u, the list of true node values nodeV and the skeleton. So when the table value
  of node u is the true value (tab_below, Pnp1796), the pc cell holds the true pc and the decoded own
  output cells of every register r < K are the true node value (tv_cells, through nthLL_gLL). These
  are the source and own lists the honest readout comparison readout_pad (Pnp1701) is stated for.

  tv_cells.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1479
import found.Pnp1261

namespace Found.Pnp1798

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp743 (gLL nthLL nthLL_gLL)
open Found.Pnp1261 (v2)
open Found.Pnp1479 (tv tvF)

theorem tv_cells (xs : List (List Bool)) (kk W K : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (sk : Nat -> List (Prod Nat Nat)) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (u : Nat) (h : tv xs kk W K Ps pcT sk u = v2 mw xw p b sz c K u) :
    pcT u = (Found.Pnp1244.St mw xw p b c (u + 1)).pc /\
      forall r, r < K -> tvF xs kk W Ps u r = Found.Pnp1251.nodeV mw xw p b sz c r u := by
  have h1 : (pcT u, gLL (tvF xs kk W Ps u) K) =
      ((Found.Pnp1244.St mw xw p b c (u + 1)).pc, gLL (fun r => Found.Pnp1251.nodeV mw xw p b sz c r u) K) :=
    congrArg (fun x : Found.Pnp752.V2 => x.1) h
  refine ⟨congrArg (fun x : Prod Nat (List (List (Option Bool))) => x.1) h1, fun r hr => ?_⟩
  have h2 := congrArg (fun x : Prod Nat (List (List (Option Bool))) => nthLL x.2 r) h1
  have e1 := nthLL_gLL (tvF xs kk W Ps u) K r hr
  have e2 := nthLL_gLL (fun r => Found.Pnp1251.nodeV mw xw p b sz c r u) K r hr
  exact e1.symm.trans (h2.trans e2)

end Found.Pnp1798

#print axioms Found.Pnp1798.tv_cells
