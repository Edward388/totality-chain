/-
  T330 piece 1987. found/Pnp1987 -- the goal item of the honest witness string (route (a)-2, concrete
  checker H10 step (iv), PNP_MAP note 91 progress 671): the goal item fields are itemF W j pc recs ro T
  (Pnp1849): node field j + 1, pc field, 8 T record fields, then the readouts ro r 0, ro r 1 of every
  register r < T. Placed at QG past the item list (Pnp1985), its node field reads j + 1 (goal_node,
  the hypothesis hj of the checker step when j + 1 < 2^W) and readout e of register r reads ro r e
  (goal_ro: with ro r 0 = bitsW W kk this is the key field hypothesis hf0).

  goal_nth0, goal_nthR, goal_pos, goal_node, goal_ro.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1986
import found.Pnp1849
import found.Pnp1362
import found.Pnp1437
import found.Pnp1339
import lib.Semi

namespace Found.Pnp1987

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1865 (setS)
open Found.Pnp1898 (fnL)
open Found.Pnp1653 (AllW putFs nthL)
open Found.Pnp1654 (putAll)
open Found.Pnp1430 (fN)
open Found.Pnp1385 (bitsW)
open Found.Pnp1849 (itemF roL)
open Found.Pnp1362 (oC)
open Found.Pnp1437 (itemP)
open Found.Pnp1339 (fldA)

theorem goal_nth0 (W j pc T : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) :
    nthL (itemF W j pc recs ro T) 0 = bitsW W (j + 1) := rfl

theorem goal_nthR (W j pc T : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool)
    (hr : recs.length = 8 * T) (r e : Nat) (hrT : r < T) (he : e < 2) :
    nthL (itemF W j pc recs ro T) (2 + 8 * T + (2 * r + e)) = ro r e := by
  have e1 : 2 + 8 * T + (2 * r + e) = (recs.length + (2 * r + e)) + 2 := by rw [hr]; lib_nat
  rw [e1]
  show nthL (recs ++ roL ro T) (recs.length + (2 * r + e)) = ro r e
  rw [Found.Pnp1849.nthL_app2]
  exact Found.Pnp1849.roL_nth ro T r e hrT he

theorem goal_pos (QG W T r e : Nat) :
    oC (itemP QG W + 8 * W * T) W r + e * W = QG + (2 + 8 * T + (2 * r + e)) * W := by
  show QG + 1 * W + 1 * W + 8 * W * T + r * (2 * W) + e * W = QG + (2 + 8 * T + (2 * r + e)) * W
  lib_nat

theorem goal_node (xs1 : List (List Bool)) (k N W Q0 QG j pc T : Nat) (Fs recs : List (List Bool))
    (ro : Nat -> Nat -> List Bool) (gY : Nat -> Bool)
    (hk : k < xs1.length) (hw : AllW W Fs) (hwG : AllW W (itemF W j pc recs ro T))
    (hQ : Q0 + Fs.length * W <= QG) (hn : QG + 0 * W + W <= N) (hj : j + 1 < Found.Pnp1179.pw 2 W) :
    binV (fN (setS xs1 k (fnL (putAll [] (putFs Q0 W Fs (putFs QG W (itemF W j pc recs ro T) gY))) N)) k QG W 0) = j + 1 := by
  show binV (rdL _ k (QG + 0 * W) W []) = j + 1
  rw [Found.Pnp1986.hon_goal xs1 k N W Q0 QG 0 Fs _ gY hk hw hwG (Nat.zero_lt_succ _)
    (Found.Pnp1385.len_bitsW W (j + 1)) hQ hn]
  exact Found.Pnp1385.binV_bitsW W (j + 1) hj

theorem goal_ro (xs1 : List (List Bool)) (k N W Q0 QG j pc T : Nat) (Fs recs : List (List Bool))
    (ro : Nat -> Nat -> List Bool) (gY : Nat -> Bool)
    (hk : k < xs1.length) (hw : AllW W Fs) (hwG : AllW W (itemF W j pc recs ro T)) (hr : recs.length = 8 * T)
    (hQ : Q0 + Fs.length * W <= QG) (hn : QG + (2 + 8 * T + 2 * T) * W <= N) (r e : Nat) (hrT : r < T) (he : e < 2) :
    fldA (setS xs1 k (fnL (putAll [] (putFs Q0 W Fs (putFs QG W (itemF W j pc recs ro T) gY))) N)) k
      (oC (itemP QG W + 8 * W * T) W r) W e = ro r e := by
  have hlt : 2 * r + e < 2 * T :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left he (2 * r)) (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hrT))
  have hlen : (itemF W j pc recs ro T).length = 2 + 8 * T + 2 * T := by
    show (recs ++ roL ro T).length + 1 + 1 = 2 + 8 * T + 2 * T
    rw [Found.Pnp1849.len_app', hr, Found.Pnp1849.len_roL]
    lib_nat
  have ht : 2 + 8 * T + (2 * r + e) < (itemF W j pc recs ro T).length := by
    rw [hlen]; exact Nat.add_lt_add_left hlt _
  have hn2 : QG + (2 + 8 * T + (2 * r + e)) * W + W <= N :=
    Nat.le_trans (by
      have e2 : QG + (2 + 8 * T + (2 * r + e)) * W + W = QG + ((2 + 8 * T + (2 * r + e)) + 1) * W := by lib_nat
      rw [e2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.add_le_add_left (Nat.succ_le_of_lt hlt) (2 + 8 * T))) QG) hn
  show rdL _ k (oC (itemP QG W + 8 * W * T) W r + e * W) W [] = ro r e
  rw [goal_pos QG W T r e, Found.Pnp1986.hon_goal xs1 k N W Q0 QG _ Fs _ gY hk hw hwG ht
    (Found.Pnp1675.allW_nth W _ _ hwG ht) hQ hn2]
  exact goal_nthR W j pc T recs ro hr r e hrT he

end Found.Pnp1987

#print axioms Found.Pnp1987.goal_nth0
#print axioms Found.Pnp1987.goal_nthR
#print axioms Found.Pnp1987.goal_pos
#print axioms Found.Pnp1987.goal_node
#print axioms Found.Pnp1987.goal_ro
