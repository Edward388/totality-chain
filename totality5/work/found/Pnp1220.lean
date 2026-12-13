/-
  T330 piece 1220. found/Pnp1220 -- choosing the diagonal input length (route (a)-2, PNP_MAP note 91
  progress 22, step (v-3), arithmetic: the code of a program in front of s is the code in front of
  the empty string plus |s| (len_encP0); the pre-check bound sp T Z k is below (Z + 1)^k (T + 1)
  (sp_le); for a time bound t of order o(n) and constants E, Z, W there are T' and m such that the
  length n = E + (T' + 1 + 1 + m) of a code of size E followed by T' + 1 in unary and m padding bits
  has t n <= T', sp (T' + 1) Z 28 <= n and (T' + 1) (W + 2) <= n (pick)).

  len_encP0, sp_le, pick.
    * len_encP0, sp_le, pick.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1219
import found.Pnp1169
import found.Pnp1181
import found.Pnp1179
import found.Pnp1129
import lib.Semi

namespace Found.Pnp1220

open Found.Pnp774 (IIns)
open Found.Pnp822 (encP)
open Found.Pnp1179 (pw)
open Found.Pnp1181 (sp)
open Found.Pnp1219 (oSmall)

theorem len_encP0 : forall (P : List IIns) (s : List Bool), (encP P s).length = (encP P []).length + s.length
  | [], s => Nat.add_comm _ _
  | i :: p, s => by
    rw [Found.Pnp1169.len_encP i p s, Found.Pnp1169.len_encP i p [], len_encP0 p s]
    exact Nat.add_right_comm _ _ _

theorem e_sp (Z S : Nat) : Z * (S + 1) + 1 <= (Z + 1) * (S + 1) := by
  have e : (Z + 1) * (S + 1) = Z * (S + 1) + (S + 1) := by lib_nat
  rw [e]
  exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le S)) _

theorem e_one (a : Nat) : 1 * a = a := by lib_nat

theorem e_ma (a b c : Nat) : a * b * c = a * (b * c) := by lib_nat

theorem sp_le (T Z : Nat) : forall k, sp T Z k + 1 <= pw (Z + 1) k * (T + 1)
  | 0 => by
    show T + 1 <= 1 * (T + 1)
    rw [e_one]; exact Nat.le_refl _
  | k + 1 => by
    show Z * (sp T Z k + 1) + 1 <= (Z + 1) * pw (Z + 1) k * (T + 1)
    rw [e_ma]
    exact Nat.le_trans (e_sp Z _) (Nat.mul_le_mul_left _ (sp_le T Z k))

theorem e_two (a : Nat) : a + a = 2 * a := by lib_nat

theorem le_half (a n : Nat) (h : 2 * a <= 2 * n) : a <= n := by
  cases Nat.lt_or_ge n a with
  | inl l =>
    have : 2 * n < 2 * a := Nat.mul_lt_mul_of_pos_left l (Nat.succ_pos 1)
    exact absurd h (Nat.not_le_of_gt this)
  | inr g => exact g

theorem e_pk (A T : Nat) : A * (T + 1 + 1) <= (A + A) * (T + 1) := by
  have e : (A + A) * (T + 1) = A * (T + 1 + 1) + A * T := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem pick (E Z W : Nat) (t : Nat -> Nat) (ht : oSmall t) :
    Exists fun T' => Exists fun m => t (E + (T' + 1 + 1 + m)) <= T' /\
      sp (T' + 1) Z 28 <= E + (T' + 1 + 1 + m) /\ (T' + 1) * (W + 2) <= E + (T' + 1 + 1 + m) := by
  let A := pw (Z + 1) 28
  let D := (A + A) + (W + 2) + 2
  obtain ⟨N, hN⟩ := ht D
  let n := N + 2 * (E + 2)
  have hD := hN n (Nat.le_add_right _ _)
  let T' := t n
  have hA : (A + A) * (T' + 1) <= n := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right _ (W + 2)) (Nat.le_add_right _ 2))) hD
  have hW : (W + 2) * (T' + 1) <= n := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_left (W + 2) (A + A)) (Nat.le_add_right _ 2))) hD
  have h2 : 2 * (T' + 1) <= n := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left 2 _)) hD
  have hE : E + (T' + 1 + 1) <= n := by
    refine le_half _ _ ?_
    have e : 2 * (E + (T' + 1 + 1)) = 2 * (T' + 1) + 2 * (E + 1) := by lib_nat
    have e2 : 2 * n = n + n := (e_two n).symm
    rw [e, e2]
    exact Nat.add_le_add h2 (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ _)) (Nat.le_add_left _ N))
  obtain ⟨m, em⟩ := Found.Pnp1129.le_ex hE
  have en : E + (T' + 1 + 1 + m) = n := by rw [em]; exact (Nat.add_assoc _ _ _).symm
  refine ⟨T', m, ?_, ?_, ?_⟩
  · rw [en]; exact Nat.le_refl _
  · rw [en]
    exact Nat.le_trans (Nat.le_of_succ_le (sp_le (T' + 1) Z 28)) (Nat.le_trans (e_pk A T') hA)
  · rw [en, Nat.mul_comm]; exact hW

end Found.Pnp1220

#print axioms Found.Pnp1220.len_encP0
#print axioms Found.Pnp1220.e_sp
#print axioms Found.Pnp1220.e_one
#print axioms Found.Pnp1220.e_ma
#print axioms Found.Pnp1220.sp_le
#print axioms Found.Pnp1220.e_two
#print axioms Found.Pnp1220.le_half
#print axioms Found.Pnp1220.e_pk
#print axioms Found.Pnp1220.pick
