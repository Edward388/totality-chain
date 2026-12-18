/-
  T330 piece 1558. found/Pnp1558 -- the acceptance check on the window block (route (a)-2, PNP_MAP
  note 91 progress 191, check (C2) at the last node): after the goal block check (c2_run, Pnp1557)
  the window block WReady R W s jv (Pnp1432) on the base V = R + 24 holds the W supply at V + 5, the
  node bits jv at V + 6 and empty registers V + 1 .. V + 4 and V + 13 .. V + 17. The acceptance check
  AccAt (Pnp1552) placed with supply V + 5, group V, pointer V + 6, temporaries V + 13 .. V + 16 and
  load register V + 17 runs from there (acc_win): it ends at Y only if the acceptance test accPc a
  holds on the table value of the node j + 1 with node bits jv (acc_ok).

  acc_win.
    * acc_win.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1552
import found.Pnp1432
import found.Pnp1507

namespace Found.Pnp1558

open Found.Pnp70 (bsel)
open Found.Pnp774 (IIns binV)
open Found.Pnp779 (onesL)
open Found.Pnp799 (IRuns)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1353 (eqB)
open Found.Pnp1432 (WReady)
open Found.Pnp1479 (tv)
open Found.Pnp1502 (pcTab)
open Found.Pnp1549 (accPc)
open Found.Pnp1552 (AccAt)

theorem kb' (V c d : Nat) (h : Nat.beq c d = false) : Nat.beq (V + c) (V + d) = false :=
  Found.Pnp1507.kb V c d h

/-- The acceptance check from the window block: it accepts only on the accepting pc. -/
theorem acc_win (xs : List (List Bool)) (q : List IIns) (o a k R W s a1 a2 Y Nn : Nat) (ps jv : List Bool)
    (he : AccAt q o a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13) (R + 24 + 14) (R + 24 + 15)
      (R + 24 + 16) (R + 24 + 17) a1 a2 Y Nn ps)
    (x : Nat -> List Bool) (hx : WReady R W s jv x) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) (onesL a)) Y Nn) y := by
  have j4 : forall c, c = 13 \/ c = 14 \/ c = 15 \/ c = 16 \/ c = 17 \/ c = 5 \/ c = 6 ->
      forall j, 1 <= j -> j <= 4 -> Nat.beq (R + 24 + c) (R + 24 + j) = false := fun c hc j h1 h4 => by
    apply kb'
    match j, h1, h4 with
    | 1, _, _ => rcases hc with h | h | h | h | h | h | h <;> (rw [h]; rfl)
    | 2, _, _ => rcases hc with h | h | h | h | h | h | h <;> (rw [h]; rfl)
    | 3, _, _ => rcases hc with h | h | h | h | h | h | h <;> (rw [h]; rfl)
    | 4, _, _ => rcases hc with h | h | h | h | h | h | h <;> (rw [h]; rfl)
    | 0, h1, _ => exact absurd h1 (Nat.not_succ_le_zero 0)
    | j + 5, _, h4 => exact absurd h4 (Nat.not_succ_le_self 4 |> fun t h' => t (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j)))))) h'))
  obtain ⟨N, y, R1, _⟩ := Found.Pnp1552.acc_run xs q o a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13)
    (R + 24 + 14) (R + 24 + 15) (R + 24 + 16) (R + 24 + 17) a1 a2 Y Nn ps he
    (j4 13 (Or.inl rfl)) (kb' _ 5 13 rfl) (j4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (j4 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (kb' _ 6 13 rfl) (kb' _ 6 5 rfl)
    ⟨kb' _ 13 14 rfl, kb' _ 13 15 rfl, kb' _ 13 16 rfl, kb' _ 14 15 rfl, kb' _ 14 16 rfl, kb' _ 15 16 rfl⟩
    (fun i hi => by
      rcases hi with h | h | h | h <;> rw [h]
      · exact ⟨j4 14 (Or.inr (Or.inl rfl)), kb' _ 14 5 rfl, kb' _ 14 6 rfl⟩
      · exact ⟨j4 15 (Or.inr (Or.inr (Or.inl rfl))), kb' _ 15 5 rfl, kb' _ 15 6 rfl⟩
      · exact ⟨j4 16 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), kb' _ 16 5 rfl, kb' _ 16 6 rfl⟩
      · exact ⟨j4 17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), kb' _ 17 5 rfl, kb' _ 17 6 rfl⟩)
    (kb' _ 17 13 rfl) (kb' _ 17 14 rfl) (kb' _ 17 15 rfl) (kb' _ 17 16 rfl)
    W jv x hx.v5 (hx.lo 1 rfl rfl rfl rfl rfl) (hx.lo 2 rfl rfl rfl rfl rfl) (hx.lo 3 rfl rfl rfl rfl rfl)
    (hx.lo 4 rfl rfl rfl rfl rfl) hx.v6 (hx.lo 13 rfl rfl rfl rfl rfl) (hx.lo 14 rfl rfl rfl rfl rfl)
    (hx.lo 15 rfl rfl rfl rfl rfl) (hx.mid 16 rfl rfl) (hx.mid 17 rfl rfl)
  exact ⟨N, y, R1⟩

end Found.Pnp1558

#print axioms Found.Pnp1558.kb'
#print axioms Found.Pnp1558.acc_win
