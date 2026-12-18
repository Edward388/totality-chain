/-
  T330 piece 1787. found/Pnp1787 -- the goal cell of block 0 in the final form (route (a)-2, PNP_MAP
  note 91 progress 438, completeness step H9c1): for the delayed program P' = dlyP P (b + 1) started
  at pc |P| + 1 with empty registers (Pnp1772-1775), the certificate set jOff J (node 0 outside J,
  Pnp1777), any values g and any skeleton H whose node-1 entry is the (0, 0) skeleton (sk1_zero,
  Pnp1782, from zero node checks), the goal cell of block 0 holds through every witness list when the
  goal block N is at least 1 (block0_cell): the block-0 value of F2 is the true value v2 0 (by the
  definition of F2, Pnp1261), whose skeleton part is the (0, 0) skeleton (v2_dly0), and qc0_of with
  z0_off (Pnp1771, Pnp1777) give the cell.

  block0_cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1775
import found.Pnp1777

namespace Found.Pnp1787

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp740 (skL)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1287 (prP)
open Found.Pnp1772 (dlyP)
open Found.Pnp1775 (eR)
open Found.Pnp1777 (jOff)

theorem block0_cell (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (hsk : H 1 = skL (fun _ => (0, 0)) k)
    (d : V2) (kc : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (J : Nat -> Bool) (g : Nat -> V2)
    (Acc : V2 -> Bool) (N B : Nat) (hN : 1 <= N) :
    forall w : List (Prod Nat V2), w.length <= B ->
      Cons d (prP kc C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) k H) (jOff J) g w ->
      CovW (prP kc C) (jOff J) w 0 ->
      Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) k H) (jOff J) g H Acc N 0
        (valW d (prP kc C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) k H) (jOff J) g w 0)
        (look (vw d (jOff J) g w) (prP kc C 0)) := by
  apply Found.Pnp1771.qc0_of d kc C _ (jOff J) g H Acc N B
  apply Found.Pnp1777.z0_off _ (jOff J) rfl g H Acc N hN
  show H 1 = (Found.Pnp1261.v2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) k 0).2
  rw [Found.Pnp1775.v2_dly0 mw xw P hP b sz k]
  exact hsk

end Found.Pnp1787

#print axioms Found.Pnp1787.block0_cell
