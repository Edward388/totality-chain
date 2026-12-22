/-
  T330 piece 2402. found/Pnp2402 -- the run of the universal verifier on a standard input (cell 3, step (S0')).

  u_run: uP k (Pnp2400) started at pc 0 on inpR (enc z w') ends at its last pc with output bit uR k z w'. The front
  (Pnp2398) first tests |w'| against the clock |z|^(k+1). On false it lands on push 16 false; on true it puts the
  input back and the back part (Pnp2401) runs. The number of steps is at most fB k |z| plus, on the true branch only,
  bB z w'. So a long certificate costs no more than the clock.
    * fB, peel, runs0, u_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2401
import lib.Semi

namespace Found.Pnp2402

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (shift Frag Runs)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other frag_self)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2377 (push_step)
open Found.Pnp2387 (beq_eq)
open Found.Pnp2391 (powB)
open Found.Pnp2398 (frontP front_run frag_mid2)
open Found.Pnp2400 (uB uP uR front_len uP_len)
open Found.Pnp2401 (Lz backR bB back_run)

def fB (k n : Nat) : Nat := 19 * n + 14 + powB (k + 1) 1 n + 7 * (1 * n ^ (k + 1)) + 1

theorem peel (y : Nat -> List Bool) (i : Nat) (hm : memN i [13, 40, 60, 61, 62, 63, 64, 65, 75, 76] = true) (hi : memN i Lz = true)
    (h40 : y 40 = []) (h60 : y 60 = []) (h61 : y 61 = []) (h62 : y 62 = []) (h63 : y 63 = []) (h64 : y 64 = [])
    (h65 : y 65 = []) (h75 : y 75 = []) (h76 : y 76 = []) : y i = [] := by
  cases e0 : Nat.beq i 13 with
  | true =>
    rw [beq_eq i 13 e0] at hi
    cases hi
  | false =>
    cases e1 : Nat.beq i 40 with
    | true =>
      rw [beq_eq i 40 e1]
      exact h40
    | false =>
      cases e2 : Nat.beq i 60 with
      | true =>
        rw [beq_eq i 60 e2]
        exact h60
      | false =>
        cases e3 : Nat.beq i 61 with
        | true =>
          rw [beq_eq i 61 e3]
          exact h61
        | false =>
          cases e4 : Nat.beq i 62 with
          | true =>
            rw [beq_eq i 62 e4]
            exact h62
          | false =>
            cases e5 : Nat.beq i 63 with
            | true =>
              rw [beq_eq i 63 e5]
              exact h63
            | false =>
              cases e6 : Nat.beq i 64 with
              | true =>
                rw [beq_eq i 64 e6]
                exact h64
              | false =>
                cases e7 : Nat.beq i 65 with
                | true =>
                  rw [beq_eq i 65 e7]
                  exact h65
                | false =>
                  cases e8 : Nat.beq i 75 with
                  | true =>
                    rw [beq_eq i 75 e8]
                    exact h75
                  | false =>
                    cases e9 : Nat.beq i 76 with
                    | true =>
                      rw [beq_eq i 76 e9]
                      exact h76
                    | false =>
                      have hf : memN i [13, 40, 60, 61, 62, 63, 64, 65, 75, 76] = false := by
                        show (Nat.beq i 13 || (Nat.beq i 40 || (Nat.beq i 60 || (Nat.beq i 61 || (Nat.beq i 62 || (Nat.beq i 63 ||
                          (Nat.beq i 64 || (Nat.beq i 65 || (Nat.beq i 75 || (Nat.beq i 76 || false)))))))))) = false
                        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
                        rfl
                      rw [hf] at hm
                      cases hm

theorem runs0 (prog : List Ins) (o : Nat) (x : Nat -> List Bool) : Runs prog 0 o x o x :=
  And.intro rfl (fun _ => rfl)

set_option maxRecDepth 20000 in
theorem u_run (k : Nat) (z w' : List Bool) :
    Exists fun N => Exists fun y => Runs (uP k) N 0 (inpR (enc z w')) (uP k).length y /\
      Found.Owf4.outBit (y 16) = uR k z w' /\
      N <= fB k z.length + (match Nat.ble w'.length (1 * z.length ^ (k + 1)) with
        | true => bB z w'
        | false => 0) := by
  have hf0 := frag_self (uP k)
  have fF : Frag (uP k) 0 (frontP k 1129) := frag_pre (uP k) 0 _ _ hf0
  have fBk : Frag (uP k) (0 + (45 + 26 * (k + 1))) uB :=
    frag_mid2 (uP k) 0 (45 + 26 * (k + 1)) (frontP k 1129) uB [] hf0 (front_len k 1129)
  have fr := front_run (uP k) 0 k 1129 fF z w' 0 0 (inpR (enc z w')) (inpR (enc z w')) (runs0 _ 0 _)
    (inpR_13 _) (inpR_other _ 40 rfl) (inpR_other _ 60 rfl) (inpR_other _ 61 rfl) (inpR_other _ 62 rfl)
    (inpR_other _ 63 rfl) (inpR_other _ 64 rfl) (inpR_other _ 65 rfl) (inpR_other _ 75 rfl) (inpR_other _ 76 rfl)
  rw [uP_len]
  show Exists fun N => Exists fun y => Runs (uP k) N 0 (inpR (enc z w')) (45 + 26 * (k + 1) + 1108) y /\
      Found.Owf4.outBit (y 16) = (match Nat.ble w'.length (1 * z.length ^ (k + 1)) with
        | false => false
        | true => backR z w') /\
      N <= fB k z.length + (match Nat.ble w'.length (1 * z.length ^ (k + 1)) with
        | true => bB z w'
        | false => 0)
  cases hb : Nat.ble w'.length (1 * z.length ^ (k + 1)) with
  | false =>
    rw [hb] at fr
    obtain ⟨M, y1, b1, r1, _⟩ := fr
    have e : 0 + 23 + 26 * (k + 1) + 1129 = 0 + (45 + 26 * (k + 1)) + 1107 := by lib_nat
    rw [e] at r1
    obtain ⟨y2, r2, c16, _⟩ := push_step (uP k) M 0 (inpR (enc z w')) _ y1 r1 16 false (fBk 1107 _ rfl)
    have e2 : 0 + (45 + 26 * (k + 1)) + 1107 + 1 = 45 + 26 * (k + 1) + 1108 := by lib_nat
    rw [e2] at r2
    refine Exists.intro (M + 1) (Exists.intro y2 (And.intro r2 (And.intro ?_ ?_)))
    · rw [c16]
      rfl
    · show M + 1 <= fB k z.length + 0
      exact Nat.add_le_add_right (Nat.le_trans b1 (Nat.le_of_eq (Found.Pnp2389.zadd _))) 1
  | true =>
    rw [hb] at fr
    obtain ⟨M, y1, b1, r1, a13, a40, a60, a61, a62, a63, a64, a65, a75, a76, g1⟩ := fr
    have hz : forall i, memN i Lz = true -> y1 i = [] := by
      intro i hi
      cases hm : memN i [13, 40, 60, 61, 62, 63, 64, 65, 75, 76] with
      | false =>
        rw [g1 i hm]
        exact inpR_other _ i (memN_false i 13 _ hm).1
      | true => exact peel y1 i hm hi a40 a60 a61 a62 a63 a64 a65 a75 a76
    obtain ⟨M2, y2, b2, r2, o2⟩ := back_run (uP k) (0 + (45 + 26 * (k + 1))) fBk z w' M 0 (inpR (enc z w')) y1 r1 a13 hz
    have e2 : 0 + (45 + 26 * (k + 1)) + 1108 = 45 + 26 * (k + 1) + 1108 := by lib_nat
    rw [e2] at r2
    refine Exists.intro M2 (Exists.intro y2 (And.intro r2 (And.intro o2 ?_)))
    show M2 <= fB k z.length + bB z w'
    rw [Found.Pnp2389.zadd] at b1
    have e : fB k z.length + bB z w' = (19 * z.length + 14 + powB (k + 1) 1 z.length + 7 * (1 * z.length ^ (k + 1))) +
        bB z w' + 1 := by
      show 19 * z.length + 14 + powB (k + 1) 1 z.length + 7 * (1 * z.length ^ (k + 1)) + 1 + bB z w' = _
      lib_nat
    rw [e]
    exact Nat.le_trans b2 (Nat.le_trans (Nat.add_le_add_right b1 _) (Nat.le_add_right _ _))

end Found.Pnp2402

#print axioms Found.Pnp2402.peel
#print axioms Found.Pnp2402.runs0
#print axioms Found.Pnp2402.u_run
