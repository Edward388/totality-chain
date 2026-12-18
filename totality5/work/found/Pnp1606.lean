/-
  T330 piece 1606. found/Pnp1606 -- the run pre-check is the hypothesis pre-check (route (a)-2,
  PNP_MAP note 91 progress 246): coRd (Pnp1596), the pre-check the readout loops c1_runP3o (Pnp1605)
  and c2_runo (Pnp1602) report, with field width and node width 2 h, readout base itemP Q (2 h) + 8 (2 h) T,
  count slots psK, shifted slots P1 and claim slots Wps (2 r), is coO (Pnp1595) at the readout record
  oC (itemP Q (2 h) + 8 (2 h) T) (2 h) r (coRd_coO, by definition). hco_items and hco_goal turn the run
  facts into the hypothesis hco of pad_allCo and goal_qcCo (Pnp1595).

  coRd_coO, hco_items, hco_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1595
import found.Pnp1596

namespace Found.Pnp1606

open Found.Pnp1362 (oC)
open Found.Pnp1437 (itemP)
open Found.Pnp1430 (fN)

theorem coRd_coO (xs : List (List Bool)) (k s h T Q : Nat) (psK P1 Wps : Nat -> List Bool) (jv : List Bool) (r : Nat) :
    Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP Q (2 * h) + 8 * (2 * h) * T) psK P1 (fun r => Wps (2 * r + 0)) jv r =
      Found.Pnp1595.coO xs k s h psK P1 Wps jv (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) r := rfl

/-- The run facts of the listed items give hco of pad_allCo. -/
theorem hco_items (xs : List (List Bool)) (k s h T n : Nat) (Qf : Nat -> Nat) (psK P1 Wps : Nat -> List Bool)
    (h1 : forall i, i < n -> forall r, r < T ->
      Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) psK P1 (fun r => Wps (2 * r + 0))
        (fN xs k (Qf i) (2 * h) 0) r = true) :
    forall i, i < n -> forall r, r < T ->
      Found.Pnp1595.coO xs k s h psK P1 Wps (fN xs k (Qf i) (2 * h) 0)
        (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) r = true :=
  fun i hi r hr => (coRd_coO xs k s h T (Qf i) psK P1 Wps _ r).symm.trans (h1 i hi r hr)

/-- The run facts of the goal block give hco of goal_qcCo. -/
theorem hco_goal (xs : List (List Bool)) (k s h T Q : Nat) (psK P1 Wps : Nat -> List Bool)
    (h1 : forall r, r < T ->
      Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP Q (2 * h) + 8 * (2 * h) * T) psK P1 (fun r => Wps (2 * r + 0))
        (fN xs k Q (2 * h) 0) r = true) :
    forall r, r < T ->
      Found.Pnp1595.coO xs k s h psK P1 Wps (fN xs k Q (2 * h) 0) (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) r = true :=
  fun r hr => (coRd_coO xs k s h T Q psK P1 Wps _ r).symm.trans (h1 r hr)

end Found.Pnp1606

#print axioms Found.Pnp1606.coRd_coO
#print axioms Found.Pnp1606.hco_items
#print axioms Found.Pnp1606.hco_goal
