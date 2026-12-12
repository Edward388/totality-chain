/-
  T330 piece 748. found/Pnp748 -- the output wire carries the program's output bit (route (a)-3,
  step (a3-2)).

  If the register program D (ProgOK D R, 16 < R) halts on input l after N steps with registers y,
  and T is at least the simulation time N * pe stepE (regSz + N) of Pnp57, then the output wire of
  Pnp745 (tracks 18 = trA 16 and trV R 16 of register 16) carries outBit (y 16) (rm_out). Proof:
  the registers are laid from cell T + 2 at time T (Pnp719.rm_frozen), the last cell Wc stays blank
  (Pnp44.preserve on the fixed-width machine), and Pnp739.out_ok reads the top bit.
    * start_inside, start_blank, a_lt, v_lt, rm_out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp745
import found.Pnp719

namespace Found.Pnp748

open Found.Pnp3 (pe)
open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins)
open Found.Pnp679 (rdW accC evalC)
open Found.Pnp43 (K rule)
open Found.Pnp44 (TCk tmRun Inside preserve)
open Found.Pnp54 (regSz stepE)
open Found.Pnp56 (mach code code_len)
open Found.Pnp57 (ProgOK)
open Found.Pnp58 (startT)
open Found.Pnp59 (inpR)
open Found.Pnp712 (shT shT_add)
open Found.Pnp715 (genC)
open Found.Pnp727 (inF)
open Found.Pnp730 (shF)
open Found.Pnp733 (machF machF_next runF nxt_len)
open Found.Pnp736 (Wc inside_mono start_far)
open Found.Pnp739 (out_ok)
open Found.Pnp742 (topF)
open Found.Pnp745 (ixT nO nO_add out_wire)
open Found.Owf4 (outBit)

theorem start_inside (D : List Ins) (R : Nat) (l : List Bool) (T : Nat) :
    Inside (machF (mach D R D.length)) (Wc T l.length) T
      (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0)) :=
  inside_mono _ _ _ T _ (Found.Pnp709.inside_far _ _ T rfl)
    (by
      show T + 1 + T + 2 <= T + 1 + (T + 1 + l.length + 1)
      rw [Nat.add_assoc (T + 1) T 2]
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right (T + 1) l.length) 1 |>
        fun q => Nat.le_trans (Nat.le_of_eq (Nat.add_assoc T 1 1)) q) (T + 1))

theorem start_blank (D : List Ins) (R : Nat) (l : List Bool) (T : Nat) :
    forall i, i < (machF (mach D R D.length)).k + 1 ->
      (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0)).tape (Wc T l.length) i = false := by
  intro i _
  show shT (T + 1) (startT R (inpR l)) (T + 1 + (T + 1 + l.length + 1)) i = false
  rw [shT_add, Nat.add_right_comm T 1 l.length]
  exact start_far R l (T + l.length) (Nat.le_trans (Nat.le_add_left l.length T) (Nat.le_succ _)) i

theorem a_lt (D : List Ins) (R : Nat) (hR : 16 < R) : 17 < (mach D R D.length).k :=
  Nat.lt_of_le_of_lt (Nat.le_trans hR (Nat.le_add_right R R)) (Nat.lt_succ_self (R + R))

theorem v_lt (D : List Ins) (R : Nat) (hR : 16 < R) : 16 + R + 1 < (mach D R D.length).k :=
  Nat.succ_lt_succ (Nat.add_lt_add_right hR R)

/-- The output wire carries the output bit of the program. -/
theorem rm_out (D : List Ins) (R : Nat) (hok : ProgOK D R) (hR : 16 < R) (l : List Bool) (N : Nat)
    (y : Nat -> List Bool) (hr : Found.Pnp21.Runs D N 0 (inpR l) D.length y) (T : Nat)
    (hT : N * pe stepE (regSz (inpR l) R + N) <= T) :
    rdW (accC (nthd l) (evalC (nthd l) (genC (shF (machF (mach D R D.length)) (code D.length 0) (T + 1)
        (inF (machF (mach D R D.length)) R (code D.length 0) l.length))
        (rule (machF (mach D R D.length))) (K (machF (mach D R D.length))) (Wc T l.length) T))
        [topF (ixT (machF (mach D R D.length)) (Wc T l.length) T) ((mach D R D.length).m + 17 + 2)
          ((mach D R D.length).m + (16 + R + 1) + 2) (T + 1 + 1) (nO T l.length)])
      (evalC (nthd l) (genC (shF (machF (mach D R D.length)) (code D.length 0) (T + 1)
        (inF (machF (mach D R D.length)) R (code D.length 0) l.length))
        (rule (machF (mach D R D.length))) (K (machF (mach D R D.length))) (Wc T l.length) T)).length =
    outBit (y 16) := by
  rw [out_wire D R l T 17 (16 + R + 1) (a_lt D R hR) (v_lt D R hR)]
  obtain ⟨K0, hK, hS⟩ := Found.Pnp719.rm_frozen D R (T + 1) hok N (inpR l) y hr
  have hreg := hS T (Nat.le_trans hK hT) 16 hR
  have hq : (code D.length 0).length = (mach D R D.length).m := code_len D.length 0
  have hrf := runF (mach D R D.length) (nxt_len D R D.length)
    (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0)) hq T
  have hp := (preserve (machF (mach D R D.length)) (Wc T l.length) T _ (start_inside D R l T)
    (start_blank D R l T) hq (machF_next _) T (Nat.lt_succ_self T)).1 (17 + 1)
    (Nat.succ_lt_succ (a_lt D R hR))
  rw [hrf.1] at hp
  have hz : (tmRun (mach D R D.length) T (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0))).tape
      (T + 1 + 1 + nO T l.length) (17 + 1) = false := by
    rw [nO_add]; exact hp
  exact out_ok _ (17 + 1) (16 + R + 1 + 1) (T + 1 + 1) (nO T l.length) (y 16) hreg hz

end Found.Pnp748

#print axioms Found.Pnp748.start_inside
#print axioms Found.Pnp748.start_blank
#print axioms Found.Pnp748.a_lt
#print axioms Found.Pnp748.v_lt
#print axioms Found.Pnp748.rm_out
