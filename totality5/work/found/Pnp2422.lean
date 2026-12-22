/-
  T330 piece 2422. found/Pnp2422 -- the diagonal decider up to its branch (cell 3, step (S0')).

  g_front: started on the input register file of enc z w, gP k (Pnp2421) runs its prologue (Pnp2420.gpre_run),
  jumps to the end test relocated to 200 and calls it on enc z [] (Pnp69.call_run with Pnp2409.e_run, the run kept
  inside by Pnp2421.e_closed), and is back at 70 within gpB z + eB k z [] + 2 steps. There the end bit is in 216
  (outBit = endB k z), 13 = enc z w and 193 = enc z [] are kept, every other register below 200 is empty, and
  every register from 300 on is empty (the end test names only registers below 100, Pnp2421.e_regs).
    * rel_E, g_front.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2421
import lib.Semi

namespace Found.Pnp2422

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other)
open Found.Pnp67 (Rel)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2409 (eP eB endB e_run)
open Found.Pnp2420 (gpB gpre_run)
open Found.Pnp2421 (gP f_pre f_E at_E g69 e_regs e_closed)

theorem rel_E (z : List Bool) (q : Nat -> List Bool) (q213 : q 213 = enc z [])
    (hq : forall i, memN i [13, 213, 193] = false -> q i = []) : Rel 200 (inpR (enc z [])) q q := by
  refine And.intro (fun i => ?_) (fun _ _ => rfl)
  cases hb : Nat.beq i 13 with
  | true =>
    rw [Found.Pnp2406.beq_true i 13 hb, inpR_13]
    exact q213
  | false =>
    rw [inpR_other _ i hb]
    apply hq
    show (Nat.beq (i + 200) 13 || (Nat.beq (i + 200) 213 || (Nat.beq (i + 200) 193 || false))) = false
    have l13 : 13 < i + 200 := Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le 14 200 rfl) (Nat.le_add_left 200 i)
    have l193 : 193 < i + 200 := Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le 194 200 rfl) (Nat.le_add_left 200 i)
    have e213 : Nat.beq (i + 200) 213 = false := by
      show Nat.beq (i + 200) (13 + 200) = false
      rw [Found.Pnp56.beq_add_r]
      exact hb
    rw [Found.Pnp2406.beq_gt _ 13 l13, e213, Found.Pnp2406.beq_gt _ 193 l193]
    rfl

theorem g_front (k : Nat) (z w : List Bool) :
    Exists fun M => Exists fun q => M <= gpB z + 1 + eB k z [] + 1 /\ Runs (gP k) M 0 (inpR (enc z w)) 70 q /\
      Found.Owf4.outBit (q 216) = endB k z /\ q 13 = enc z w /\ q 193 = enc z [] /\
      (forall i, i < 200 -> memN i [13, 193] = false -> q i = []) /\ (forall i, 300 <= i -> q i = []) := by
  obtain ⟨M1, q1, b1, R1, a13, a213, a193, ga⟩ := gpre_run (gP k) 0 (f_pre k) z w 0 0 (inpR (enc z w))
    (inpR (enc z w)) (Found.Pnp2402.runs0 (gP k) 0 _) (inpR_13 _) (fun i h => inpR_other _ i h)
  rw [Nat.zero_add] at b1
  have R1' := Found.Pnp2345.jmp_after (gP k) M1 0 _ 69 q1 R1 95 (g69 k)
  obtain ⟨NE, yE, rE, oE, bE⟩ := e_run k z []
  obtain ⟨NE', hNE, rE', hinE⟩ := Found.Pnp2367.runs_inside (eP k) (e_closed k) NE _ yE rE
  obtain ⟨q2, r2, q2hi, q2lo⟩ := Found.Pnp69.call_run (gP k) 95 200 (eP k) (f_E k) NE' _ yE q1 q1
    (rel_E z q1 a213 ga) rE' hinE
  have R2 := runs_seq _ _ _ _ _ _ _ _ _ R1' r2
  have R3 := Found.Pnp2345.jmp_after (gP k) _ 0 _ _ q2 R2 70 (at_E k)
  refine Exists.intro _ (Exists.intro q2 (And.intro ?_ (And.intro R3 (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ ?_)))))))
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right b1 1) (Nat.le_trans hNE bE)) 1
  · show Found.Owf4.outBit (q2 (16 + 200)) = endB k z
    rw [q2hi 16]
    exact oE
  · rw [q2lo 13 (Found.Pnp2367.ble_le 14 200 rfl), a13]
  · rw [q2lo 193 (Found.Pnp2367.ble_le 194 200 rfl), a193]
  · intro i hi hm
    rw [q2lo i hi]
    apply ga
    have m1 := memN_false i 13 _ hm
    have m2 := memN_false i 193 _ m1.2
    show (Nat.beq i 13 || (Nat.beq i 213 || (Nat.beq i 193 || false))) = false
    rw [m1.1, Found.Pnp2415.beq_lt' i 213 (Nat.lt_trans hi (Found.Pnp2367.ble_le 201 213 rfl)), m2.1]
    rfl
  · intro i hi
    obtain ⟨c, hc⟩ := Found.Pnp2413.le_split 200 i (Nat.le_trans (Found.Pnp2367.ble_le 200 300 rfl) hi)
    rw [hc, q2hi c]
    have hc100 : 100 <= c := by
      rw [hc] at hi
      cases Nat.lt_or_ge c 100 with
      | inr h => exact h
      | inl h => exact absurd (Nat.lt_of_le_of_lt hi (Nat.add_lt_add_right h 200)) (Nat.lt_irrefl _)
    rw [← rE'.2 c, Found.Pnp2406.run_frame 100 (eP k) (e_regs k) c hc100 NE' _]
    exact inpR_other _ c (Found.Pnp2415.bg c 13 (Found.Pnp2367.ble_le 14 100 rfl) hc100)

end Found.Pnp2422

#print axioms Found.Pnp2422.rel_E
#print axioms Found.Pnp2422.g_front
