/-
  T330 piece 796. found/Pnp796 -- reading one record of the log string (route (a)-2, route R1).

  bitAt on a concatenation reads the left part below its length and the right part above
  (bitAt_app_l, bitAt_app_r). Hence bit j of the record of step t (j < w + 2, t < T) sits at
  position t (w + 2) + j of the log string (bitAt_log), and the log string can be extended
  (records of earlier steps do not move: bitAt_log_ext).
    * bitAt_app_l, bitAt_app_r, bitAt_log_ext, bitAt_log.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp795
import found.Pnp765

namespace Found.Pnp796

open Found.Pnp774 (bitAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encEv encLog len_encEv len_encLog)

theorem bitAt_app_l : forall (a b : List Bool) (i : Nat), i < a.length -> bitAt (a ++ b) i = bitAt a i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: a, b, i + 1, h => bitAt_app_l a b i (Nat.lt_of_succ_lt_succ h)

theorem bitAt_app_r : forall (a b : List Bool) (i : Nat), bitAt (a ++ b) (a.length + i) = bitAt b i
  | [], b, i => by show bitAt b (0 + i) = bitAt b i; rw [Nat.zero_add]
  | x :: a, b, i => by
    show bitAt (x :: (a ++ b)) (a.length + 1 + i) = bitAt b i
    rw [Nat.add_right_comm]
    exact bitAt_app_r a b i

/-- Positions of earlier records do not move when the log grows. -/
theorem bitAt_log_ext (w : Nat) (lg : Nat -> Ev) (i : Nat) :
    forall T, i < (encLog w lg T).length -> forall k, bitAt (encLog w lg (T + k)) i = bitAt (encLog w lg T) i := by
  intro T hi k
  induction k with
  | zero => rfl
  | succ k ih =>
    show bitAt (encLog w lg (T + k) ++ encEv w (lg (T + k))) i = _
    have hl : i < (encLog w lg (T + k)).length := by
      rw [len_encLog] at hi ⊢
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_add_right T k))
    rw [bitAt_app_l _ _ _ hl, ih]

/-- Bit j of the record of step t. -/
theorem bitAt_log (w : Nat) (lg : Nat -> Ev) (t j T : Nat) (ht : t < T) (hj : j < w + 2) :
    bitAt (encLog w lg T) (t * (w + 2) + j) = bitAt (encEv w (lg t)) j := by
    obtain ⟨k, hk⟩ : Exists fun k => T = (t + 1) + k := Found.Pnp765.le_ex (t + 1) T ht
    have e1 : bitAt (encLog w lg (t + 1)) (t * (w + 2) + j) = bitAt (encEv w (lg t)) j := by
      show bitAt (encLog w lg t ++ encEv w (lg t)) (t * (w + 2) + j) = _
      have := bitAt_app_r (encLog w lg t) (encEv w (lg t)) j
      rw [len_encLog] at this
      exact this
    have hi : t * (w + 2) + j < (encLog w lg (t + 1)).length := by
      rw [len_encLog, Nat.succ_mul]
      exact Nat.add_lt_add_left hj _
    rw [hk, bitAt_log_ext w lg _ (t + 1) hi k, e1]

end Found.Pnp796

#print axioms Found.Pnp796.bitAt_app_l
#print axioms Found.Pnp796.bitAt_app_r
#print axioms Found.Pnp796.bitAt_log_ext
#print axioms Found.Pnp796.bitAt_log
