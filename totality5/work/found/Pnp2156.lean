/-
  T330 piece 2156. found/Pnp2156 -- the header branch with the front registers (route (a)-2, concrete
  checker H10 step (v), part (E6) F6b). The front test uses registers 1 .. 35 only. HS is the state on
  entry to a branch: the supplies 1 .. 7 of Pnp2155 and every register other than 1 .. 7 and the
  position register 15 empty. Out0 says every register outside 1 .. 35 is empty, the condition the final
  clearing needs. outB gives the register inequalities for such a register, hs_out shows HS gives Out0,
  and hdr_plug runs the header branch (Pnp2152) with G = 10, D = 8, Nj = 7, Ss = 3, Sw = 1 from an HS state:
  it ends at tB (chkT ... ZT.hdr) Acc Rej and on Acc in an Out0 state.

  HS, Out0, outB, hs_out, hdr_plug.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2155

namespace Found.Pnp2156

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp2108 (ZT chkT)
open Found.Pnp2123 (tB)
open Found.Pnp2149 (in4)
open Found.Pnp2152 (HdrBrAt hdr_br_run)

/-- The state on entry to a branch of the front test. -/
def HS (W s N nJ : Nat) (pj : List Bool) (y : Nat -> List Bool) : Prop :=
  y 1 = onesL W /\ y 2 = onesL W /\ y 3 = onesL s /\ y 4 = onesL (N + 3) /\ binV (y 5) = N + 1 /\
  binV (y 6) = binV pj /\ y 7 = onesL nJ /\
  forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
    Nat.beq i 5 = false -> Nat.beq i 6 = false -> Nat.beq i 7 = false -> Nat.beq i 15 = false -> y i = []

/-- Every register outside 1 .. 35 is empty. -/
def Out0 (y : Nat -> List Bool) : Prop := forall i, (i = 0 \/ 36 <= i) -> y i = []

theorem outB (i R : Nat) (h : i = 0 \/ 36 <= i) (h1 : 1 <= R) (h2 : R <= 35) : Nat.beq i R = false := by
  cases h with
  | inl e =>
    rw [e]
    cases R with
    | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
    | succ R => rfl
  | inr g => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 35) g))

theorem hs_out (W s N nJ : Nat) (pj : List Bool) (y : Nat -> List Bool) (h : HS W s N nJ pj y) : Out0 y := fun i hi =>
  h.2.2.2.2.2.2.2 i (outB i 1 hi (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)) (outB i 2 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
    (outB i 3 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 4 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
    (outB i 5 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 6 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
    (outB i 7 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) (outB i 15 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))

theorem hdr_plug (xs : List (List Bool)) (q : List IIns) (o K s W o1 Acc Rej : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool)
    (k : Nat) (he : HdrBrAt q o k 10 8 7 3 1 K s W o1 Acc Rej psK Ps ps pj)
    (N nJ : Nat) (y : Nat -> List Bool) (hy : HS W s N nJ pj y) :
    Exists fun Nn => Exists fun y' => IRuns xs q Nn o y (tB (chkT xs k psK Ps Wps ps pj s W K N nJ ZT.hdr) Acc Rej) y' /\
      (chkT xs k psK Ps Wps ps pj s W K N nJ ZT.hdr = true -> Out0 y') := by
  have e : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 6 = false -> Nat.beq i 7 = false -> Nat.beq i 15 = false -> y i = [] := hy.2.2.2.2.2.2.2
  obtain ⟨Nn, y', _, R, f⟩ := hdr_br_run xs q o k 10 8 7 3 1 K s W o1 Acc Rej psK Ps ps pj he (in4 10 8 rfl rfl rfl rfl)
    ⟨rfl, in4 10 3 rfl rfl rfl rfl⟩ ⟨rfl, in4 10 1 rfl rfl rfl rfl⟩ nJ y hy.2.2.1 hy.1 hy.2.2.2.2.2.2.1
    (e 11 rfl rfl rfl rfl rfl rfl rfl rfl) (e 12 rfl rfl rfl rfl rfl rfl rfl rfl) (e 13 rfl rfl rfl rfl rfl rfl rfl rfl)
    (e 14 rfl rfl rfl rfl rfl rfl rfl rfl) (e 8 rfl rfl rfl rfl rfl rfl rfl rfl)
  exact ⟨Nn, y', R, fun h i hi => by rw [f h i]; exact hs_out W s N nJ pj y hy i hi⟩

end Found.Pnp2156

#print axioms Found.Pnp2156.outB
#print axioms Found.Pnp2156.hs_out
#print axioms Found.Pnp2156.hdr_plug
