/-
  T330 piece 1234. found/Pnp1234 -- an indexed read sees only the top of the index register and one
  flag (route (a)-2, step (viii), PNP_MAP note 91 progress 27, route (4b): the index of rdx is the
  binary value of the whole register with the least significant bit on top (Pnp774.binV). Split the
  register into its top m bits and the rest; if the rest holds a 1, the position is at least 2^m, so
  for a string of length at most 2^m the read is past the end; otherwise the position is the value of
  the top m bits (read_window). So the outcome of a read depends only on the top m bits and on the
  flag 'some 1 below the top m bits', which a shadow register can carry at depth m).

  anyT, tk, dp; tk_dp, len_tk, e_bv, e_bv1, binV_app, binV_pos, bitAt_past, anyT_false, read_window.
    * anyT, tk, dp; binV_app, read_window.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1232
import lib.Semi

namespace Found.Pnp1234

open Found.Pnp774 (binV bitAt)
open Found.Pnp1179 (pw pw_pos)

/-- Some bit is 1. -/
def anyT : List Bool -> Bool
  | [] => false
  | b :: l => b || anyT l

/-- The top m bits. -/
def tk : Nat -> List Bool -> List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | m + 1, b :: l => b :: tk m l

/-- Below the top m bits. -/
def dp : Nat -> List Bool -> List Bool
  | 0, l => l
  | _ + 1, [] => []
  | m + 1, _ :: l => dp m l

theorem tk_dp : forall m (l : List Bool), tk m l ++ dp m l = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | m + 1, b :: l => congrArg (List.cons b) (tk_dp m l)

theorem len_tk : forall m (l : List Bool), (tk m l).length <= m
  | 0, _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | m + 1, _ :: l => Nat.succ_le_succ (len_tk m l)

theorem e_bv (a b P : Nat) : 2 * (a + P * b) = 2 * a + 2 * P * b := by lib_nat
theorem e_bv1 (a b P : Nat) : 2 * (a + P * b) + 1 = 2 * a + 1 + 2 * P * b := by lib_nat

/-- The value of a concatenation. -/
theorem binV_app : forall (l1 l2 : List Bool), binV (l1 ++ l2) = binV l1 + pw 2 l1.length * binV l2
  | [], l2 => by show binV l2 = 0 + 1 * binV l2; rw [Nat.zero_add, Found.Pnp1232.e_one]
  | false :: l1, l2 => by
    show 2 * binV (l1 ++ l2) = 2 * binV l1 + 2 * pw 2 l1.length * binV l2
    rw [binV_app l1 l2, e_bv]
  | true :: l1, l2 => by
    show 2 * binV (l1 ++ l2) + 1 = 2 * binV l1 + 1 + 2 * pw 2 l1.length * binV l2
    rw [binV_app l1 l2, e_bv1]

theorem binV_pos : forall l : List Bool, anyT l = true -> 1 <= binV l
  | [], h => Bool.noConfusion h
  | false :: l, h => by
    show 1 <= 2 * binV l
    have k := binV_pos l h
    exact Nat.le_trans k (Nat.le_trans (Nat.le_of_eq (Found.Pnp1232.e_one _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ 1)))
  | true :: l, _ => Nat.succ_le_succ (Nat.zero_le _)

theorem bitAt_past : forall (x : List Bool) (p : Nat), x.length <= p -> bitAt x p = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: x, p + 1, h => bitAt_past x p (Nat.le_of_succ_le_succ h)

theorem anyT_false : forall l : List Bool, anyT l = false -> binV l = 0
  | [], _ => rfl
  | false :: l, h => by show 2 * binV l = 0; rw [anyT_false l h]
  | true :: _, h => Bool.noConfusion h

/-- A read sees only the top m bits and the flag below them. -/
theorem read_window (x r : List Bool) (m : Nat) (hx : x.length <= pw 2 m) (hm : (tk m r).length = m \/ anyT (dp m r) = false) :
    bitAt x (binV r) = (match anyT (dp m r) with
      | true => none
      | false => bitAt x (binV (tk m r))) := by
  have e := binV_app (tk m r) (dp m r)
  rw [tk_dp] at e
  cases ef : anyT (dp m r) with
  | false =>
    show bitAt x (binV r) = bitAt x (binV (tk m r))
    rw [e, anyT_false _ ef, Nat.mul_zero, Nat.add_zero]
  | true =>
    show bitAt x (binV r) = none
    refine bitAt_past x _ ?_
    rw [e]
    cases hm with
    | inl hl =>
      rw [hl]
      exact Nat.le_trans hx (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.le_trans (Nat.mul_le_mul_left _ (binV_pos _ ef)) (Nat.le_add_left _ _)))
    | inr hf => rw [hf] at ef; exact Bool.noConfusion ef

end Found.Pnp1234
#print axioms Found.Pnp1234.tk_dp
#print axioms Found.Pnp1234.len_tk
#print axioms Found.Pnp1234.e_bv
#print axioms Found.Pnp1234.e_bv1
#print axioms Found.Pnp1234.binV_app
#print axioms Found.Pnp1234.binV_pos
#print axioms Found.Pnp1234.bitAt_past
#print axioms Found.Pnp1234.anyT_false
#print axioms Found.Pnp1234.read_window
