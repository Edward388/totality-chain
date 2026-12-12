/-
  T330 piece 807. found/Pnp807 -- the bits of one record (route (a)-2, route R1: what the
  simulator sees when it reads bit j of a record).

  ltB j n is the Boolean j < n by structural recursion. Bit j < w of the pc field uW w n is
  ltB j n (bitAt_uW), so the pc is the first position whose bit is false. Bits w and w + 1 of a
  record are the two outcome bits (bitAt_out0, bitAt_out1), and bits below w are the pc field
  (bitAt_ev_pc).
    * ltB; bitAt_uW, bitAt_ev_pc, bitAt_out0, bitAt_out1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp796

namespace Found.Pnp807

open Found.Pnp774 (bitAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (uW encO2 encEv len_uW)
open Found.Pnp796 (bitAt_app_l bitAt_app_r)

def ltB : Nat -> Nat -> Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | j + 1, n + 1 => ltB j n

theorem bitAt_uW : forall (w n j : Nat), j < w -> bitAt (uW w n) j = some (ltB j n)
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | _ + 1, 0, 0, _ => rfl
  | w + 1, 0, j + 1, h => by
    show bitAt (uW w 0) j = some (ltB (j + 1) 0)
    rw [bitAt_uW w 0 j (Nat.lt_of_succ_lt_succ h)]
    cases j with
    | zero => rfl
    | succ _ => rfl
  | _ + 1, _ + 1, 0, _ => rfl
  | w + 1, n + 1, j + 1, h => bitAt_uW w n j (Nat.lt_of_succ_lt_succ h)

theorem bitAt_ev_pc (w : Nat) (e : Ev) (j : Nat) (hj : j < w) : bitAt (encEv w e) j = some (ltB j e.pc) := by
  show bitAt (uW w e.pc ++ encO2 e.out) j = _
  rw [bitAt_app_l _ _ _ (by rw [len_uW]; exact hj), bitAt_uW w e.pc j hj]

theorem bitAt_out0 (w : Nat) (e : Ev) : bitAt (encEv w e) w = bitAt (encO2 e.out) 0 := by
  show bitAt (uW w e.pc ++ encO2 e.out) w = _
  have := bitAt_app_r (uW w e.pc) (encO2 e.out) 0
  rw [len_uW] at this
  exact this

theorem bitAt_out1 (w : Nat) (e : Ev) : bitAt (encEv w e) (w + 1) = bitAt (encO2 e.out) 1 := by
  show bitAt (uW w e.pc ++ encO2 e.out) (w + 1) = _
  have := bitAt_app_r (uW w e.pc) (encO2 e.out) 1
  rw [len_uW] at this
  exact this

end Found.Pnp807

#print axioms Found.Pnp807.bitAt_uW
#print axioms Found.Pnp807.bitAt_ev_pc
#print axioms Found.Pnp807.bitAt_out0
#print axioms Found.Pnp807.bitAt_out1
