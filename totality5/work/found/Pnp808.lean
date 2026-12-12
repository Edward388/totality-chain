/-
  T330 piece 808. found/Pnp808 -- reading the pc of a record by counting ones (route (a)-2,
  route R1: what the simulator's scan of a pc field returns).

  cntT s p r counts the bits true read from position p on, at most r of them, stopping at the
  first bit that is not true. On the log string, starting at the record of step t and reading at
  most w bits, the count is the pc of that record when the pc is at most w (cnt_pc). Helpers:
  ltB_true, ltB_self, le_cases.
    * cntT; ltB_true, ltB_self, le_cases, cnt_uW, cnt_pc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp807

namespace Found.Pnp808

open Found.Pnp774 (bitAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encEv encLog)
open Found.Pnp796 (bitAt_log)
open Found.Pnp807 (ltB bitAt_ev_pc)

def cntT (s : List Bool) : Nat -> Nat -> Nat
  | _, 0 => 0
  | p, r + 1 => match bitAt s p with
    | some true => cntT s (p + 1) r + 1
    | some false => 0
    | none => 0

theorem ltB_true : forall (j n : Nat), j < n -> ltB j n = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | j + 1, n + 1, h => ltB_true j n (Nat.lt_of_succ_lt_succ h)

theorem ltB_self : forall n : Nat, ltB n n = false
  | 0 => rfl
  | n + 1 => ltB_self n

theorem le_cases : forall (j n : Nat), j <= n -> j < n \/ j = n
  | 0, 0, _ => Or.inr rfl
  | 0, _ + 1, _ => Or.inl (Nat.succ_pos _)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, n + 1, h => match le_cases j n (Nat.le_of_succ_le_succ h) with
    | Or.inl l => Or.inl (Nat.succ_lt_succ l)
    | Or.inr e => Or.inr (congrArg Nat.succ e)

/-- Counting over a field whose bit j reads ltB j n. -/
theorem cnt_uW (s : List Bool) (base w n : Nat) (hn : n <= w)
    (hb : forall j, j < w -> bitAt s (base + j) = some (ltB j n)) :
    forall r j, j + r = w -> j <= n -> j + cntT s (base + j) r = n
  | 0, j, hj, hjn => by
    show j + 0 = n
    have e : j = w := hj
    exact Nat.le_antisymm hjn (e ▸ hn)
  | r + 1, j, hj, hjn => by
    have hjw : j < w := by
      rw [← hj]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) j)
    show j + (match bitAt s (base + j) with
      | some true => cntT s (base + j + 1) r + 1
      | some false => 0
      | none => 0) = n
    rw [hb j hjw]
    cases le_cases j n hjn with
    | inl l =>
      rw [ltB_true j n l]
      show j + (cntT s (base + j + 1) r + 1) = n
      have hj' : (j + 1) + r = w := by rw [Nat.add_right_comm]; exact hj
      have ih := cnt_uW s base w n hn hb r (j + 1) hj' l
      rw [Nat.add_comm (cntT s (base + j + 1) r) 1, ← Nat.add_assoc]
      exact ih
    | inr e =>
      rw [e, ltB_self]
      rfl

theorem cnt_pc (w : Nat) (lg : Nat -> Ev) (T t : Nat) (ht : t < T) (hpc : (lg t).pc <= w) :
    cntT (encLog w lg T) (t * (w + 2)) w = (lg t).pc := by
  have hb : forall j, j < w -> bitAt (encLog w lg T) (t * (w + 2) + j) = some (ltB j (lg t).pc) :=
    fun j hj => by
      rw [bitAt_log w lg t j T ht (Nat.lt_of_lt_of_le hj (Nat.le_add_right w 2)), bitAt_ev_pc w (lg t) j hj]
  have h := cnt_uW (encLog w lg T) (t * (w + 2)) w (lg t).pc hpc hb w 0 (Nat.zero_add w) (Nat.zero_le _)
  rw [Nat.add_zero, Nat.zero_add] at h
  exact h

end Found.Pnp808

#print axioms Found.Pnp808.ltB_true
#print axioms Found.Pnp808.ltB_self
#print axioms Found.Pnp808.le_cases
#print axioms Found.Pnp808.cnt_uW
#print axioms Found.Pnp808.cnt_pc
