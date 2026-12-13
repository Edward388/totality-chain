/-
  T330 piece 1182. found/Pnp1182 -- what the nested loops spend (route (a)-2, PNP_MAP note 91
  progress 13, step (s4b): sp T Z m >= Z^m (T + 1) for m >= 1, so a run of cost at most
  Z^m (T + 1) fits in what the pre-check spends; and sp is monotone in T and Z, at most
  (Z + 1)^m (T + 1), so for a fixed program the pre-check passes once Z^m-many times the budget fits
  in the input length).

  sp_ge, sp_le.
    * sp_ge, sp_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1181
import found.Pnp1179

namespace Found.Pnp1182

open Found.Pnp1179 (pw)
open Found.Pnp1181 (sp)

theorem sp_ge (T Z : Nat) : forall m, pw Z (m + 1) * (T + 1) <= sp T Z (m + 1)
  | 0 => by
    show Z * 1 * (T + 1) <= Z * (T + 1)
    rw [Nat.mul_one]; exact Nat.le_refl _
  | m + 1 => by
    show Z * pw Z (m + 1) * (T + 1) <= Z * (sp T Z (m + 1) + 1)
    rw [Found.Pnp1179.e_pa]
    exact Nat.mul_le_mul_left Z (Nat.le_trans (sp_ge T Z m) (Nat.le_succ _))

theorem sp_le (T Z : Nat) : forall m, sp T Z m + 1 <= pw (Z + 1) m * (T + 1)
  | 0 => by
    show T + 1 <= 1 * (T + 1)
    rw [Nat.one_mul]; exact Nat.le_refl _
  | m + 1 => by
    show Z * (sp T Z m + 1) + 1 <= (Z + 1) * pw (Z + 1) m * (T + 1)
    rw [Found.Pnp1179.e_pa]
    have h := sp_le T Z m
    have e : (Z + 1) * (pw (Z + 1) m * (T + 1)) = Z * (pw (Z + 1) m * (T + 1)) + pw (Z + 1) m * (T + 1) := by lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.mul_le_mul_left Z h) (Nat.le_trans (Nat.le_add_left 1 (sp T Z m)) h)

end Found.Pnp1182

#print axioms Found.Pnp1182.sp_ge
#print axioms Found.Pnp1182.sp_le
