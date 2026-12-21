/-
  T330 piece 2157. found/Pnp2157 -- the last-toucher branch with the front registers (route (a)-2,
  concrete checker H10 step (v), part (E6) F6b). lck_plug runs the last-toucher branch (LckSelAt, Pnp2130)
  with G = 10, J = 17, P = 18, U = 19, Nr = 20, Jk = 21, H = 22, T = 23, Wr = 24, position register 15 and
  supplies Sw = 1, Ss = 3, from a branch entry state (HS, Pnp2156) whose position register points at the
  rest z of the test name: it ends at tB of the last-toucher value of chkT on the name 1 0 z, and on Acc in
  an Out0 state (every register outside 1 .. 35 empty). lck_val: that value is lckV (Pnp2130).

  lck_val, lck_plug.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2156

namespace Found.Pnp2157

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp2108 (ZT chkT)
open Found.Pnp2114 (Pos)
open Found.Pnp2118 (dZ3)
open Found.Pnp2123 (tB)
open Found.Pnp2149 (in4)
open Found.Pnp2130 (LckSelAt lck_sel_run lckV)
open Found.Pnp2156 (HS Out0 outB hs_out)

theorem lck_val (xs : List (List Bool)) (k : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (s W K N nJ M : Nat)
    (z : List Bool) : chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 M (true :: false :: z)) = lckV xs k psK Wps s W K z := rfl

theorem lck_plug (xs : List (List Bool)) (q : List IIns) (o k k2 K Acc Rej : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool)
    (Tr : Nat -> Nat) (Te : Nat -> Nat -> Nat) (he : LckSelAt q o k k2 15 1 3 10 17 18 19 20 21 22 23 24 K Acc Rej psK Wps Tr Te)
    (s W N nJ M B : Nat) (z l : List Bool) (y : Nat -> List Bool) (hy : HS W s N nJ pj y) (hpos : y 15 = l)
    (hP0 : Pos xs k2 (binV l) z) (hB : l.length + z.length <= B) :
    Exists fun Nn => Exists fun y' => IRuns xs q Nn o y (tB (chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 M (true :: false :: z))) Acc Rej) y' /\
      (chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 M (true :: false :: z)) = true -> Out0 y') := by
  rw [lck_val]
  have e : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 6 = false -> Nat.beq i 7 = false -> Nat.beq i 15 = false -> y i = [] := hy.2.2.2.2.2.2.2
  have z0 : forall R, Nat.beq R 1 = false -> Nat.beq R 2 = false -> Nat.beq R 3 = false -> Nat.beq R 4 = false ->
      Nat.beq R 5 = false -> Nat.beq R 6 = false -> Nat.beq R 7 = false -> Nat.beq R 15 = false -> y R = [] := e
  obtain ⟨Nn, y', R, f, _⟩ := lck_sel_run xs q o k k2 15 1 3 10 17 18 19 20 21 22 23 24 K Acc Rej psK Wps Tr Te he
    ⟨(in4 10 17 rfl rfl rfl rfl), (in4 10 18 rfl rfl rfl rfl), (in4 10 19 rfl rfl rfl rfl), (in4 10 20 rfl rfl rfl rfl), (in4 10 21 rfl rfl rfl rfl), (in4 10 22 rfl rfl rfl rfl), (in4 10 1 rfl rfl rfl rfl), (in4 10 3 rfl rfl rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨(in4 10 23 rfl rfl rfl rfl), (in4 10 3 rfl rfl rfl rfl), (in4 10 1 rfl rfl rfl rfl), (in4 10 21 rfl rfl rfl rfl), (in4 10 19 rfl rfl rfl rfl), (in4 10 24 rfl rfl rfl rfl), (in4 10 20 rfl rfl rfl rfl), (in4 10 22 rfl rfl rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨(in4 10 15 rfl rfl rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl s W B z l y hpos hP0 hB (z0 17 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 24 rfl rfl rfl rfl rfl rfl rfl rfl) hy.1 hy.2.2.1
    (z0 18 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 19 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 20 rfl rfl rfl rfl rfl rfl rfl rfl)
    (z0 21 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 22 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 23 rfl rfl rfl rfl rfl rfl rfl rfl)
    (z0 11 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 12 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 13 rfl rfl rfl rfl rfl rfl rfl rfl)
    (z0 14 rfl rfl rfl rfl rfl rfl rfl rfl)
  refine ⟨Nn, y', R, fun _ i hi => ?_⟩
  have gb : forall j, 1 <= j -> j <= 4 -> Nat.beq i (10 + j) = false :=
    in4 10 i (outB i 11 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 12 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 13 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 14 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  rw [f i gb (outB i 17 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 18 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 19 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 20 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 21 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 22 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 1 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 3 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 15 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 24 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))]
  exact hs_out W s N nJ pj y hy i hi

end Found.Pnp2157

#print axioms Found.Pnp2157.lck_val
#print axioms Found.Pnp2157.lck_plug
