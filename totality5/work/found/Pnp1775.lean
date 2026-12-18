/-
  T330 piece 1775. found/Pnp1775 -- block 0 of the delayed run is a constant (route (a)-2, PNP_MAP
  note 91 progress 426, completeness step H7-f2): for the delayed program P' = dlyP P (b + 1)
  (Pnp1772) started at pc |P| + 1 with empty registers, the configuration after block 0 is the start
  (0, empty) (st1_dly). So the true value of block 0 (v2, Pnp1261) is the constant
  ((0, empty outputs), empty skeleton) (v2_dly0): every node output of block 0 is empty (its window
  ends at the empty register) and every skeleton entry is (0, 0). This is what the block-0 check Z0
  (Pnp1771) compares the table of node 0 with. Acceptance moves one block on (acc_dly): the delayed
  run is at pc a after block N + 1 iff P from (0, empty) is at pc a after block N.

  st1_dly, nodeV_dly0, v2_dly0, acc_dly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1774
import found.Pnp1553
import found.Pnp1388

namespace Found.Pnp1775

set_option autoImplicit false

open Found.Pnp20 (Cfg Ins)
open Found.Pnp774 (IIns inthI)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1772 (dlyP)
open Found.Pnp1244 (St)
open Found.Pnp743 (gLL)
open Found.Pnp740 (skL)

/-- The empty registers. -/
def eR : Nat -> List Bool := fun _ => []

theorem st1_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b : Nat) :
    St mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) eR) 1 = Cfg.mk 0 eR :=
  Found.Pnp1773.st_dly mw xw P hP b eR 0

theorem nodeV_dly0 (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz r : Nat) :
    Found.Pnp1251.nodeV mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) r 0 = [] := by
  show Found.Pnp731.cellsL ((St mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) eR) 1).regs r) _
    (((St mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) eR) 1).regs r).length - _) = []
  rw [st1_dly mw xw P hP b]
  show Found.Pnp731.cellsL [] _ (0 - _) = []
  rw [Nat.zero_sub]
  rfl

theorem top_nil : forall sz, (Found.Pnp671.top sz []).length = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem bot_nil : forall sz, (Found.Pnp671.bot sz []).length = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem v2_dly0 (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz k : Nat) :
    Found.Pnp1261.v2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) k 0 =
      ((0, gLL (fun _ => []) k), skL (fun _ => (0, 0)) k) := by
  show (((St mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) eR) 1).pc,
      gLL (fun r => Found.Pnp1251.nodeV mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) r 0) k),
    skL (fun r => ((Found.Pnp671.bot sz ((St mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) eR) 1).regs r)).length,
      (Found.Pnp671.top sz ((St mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) eR) 1).regs r)).length)) k) = _
  rw [Found.Pnp752.gLL_congr _ (fun _ => []) k (fun r _ => nodeV_dly0 mw xw P hP b sz r), st1_dly mw xw P hP b,
    Found.Pnp1388.skL_congr _ (fun _ => (0, 0)) k (fun r _ => by
      show ((Found.Pnp671.bot sz []).length, (Found.Pnp671.top sz []).length) = (0, 0)
      rw [bot_nil, top_nil])]

theorem acc_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b N : Nat) :
    (St mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) eR) (N + 1 + 1)).pc =
      (St mw xw P (b + 1) (Cfg.mk 0 eR) (N + 1)).pc := by
  rw [Found.Pnp1773.st_dly mw xw P hP b eR (N + 1)]

end Found.Pnp1775

#print axioms Found.Pnp1775.st1_dly
#print axioms Found.Pnp1775.nodeV_dly0
#print axioms Found.Pnp1775.top_nil
#print axioms Found.Pnp1775.bot_nil
#print axioms Found.Pnp1775.v2_dly0
#print axioms Found.Pnp1775.acc_dly
