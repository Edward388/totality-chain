/-
  T330 piece 1178. found/Pnp1178 -- the scanning cost and the header values are bounded by what the
  scan collects (route (a)-2, PNP_MAP note 91 progress 13: the scan of Pnp1174 leaves S = sumF P
  and |P| in unary; costP P <= 12 S + 91 |P|, and the header values w and K of the normal form
  rdx w K 1 1 1 :: rdx a c 2 2 2 :: P' are at most S; so every per-step cost of the universal check
  is bounded by a fixed formula in S and |P|).

  costF_sum, costP_sum, w_le, K_le.
    * costF_sum, costP_sum, w_le, K_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1174
import found.Pnp1172

namespace Found.Pnp1178

open Found.Pnp774 (IIns)
open Found.Pnp843 (costF sumA)
open Found.Pnp844 (flds)
open Found.Pnp847 (costP)
open Found.Pnp1174 (sumF)

theorem e_cf (a s n : Nat) : 12 * a + 10 + (12 * s + 10 * n) = 12 * (s + a) + 10 * (n + 1) := by lib_nat

theorem costF_sum : forall l : List Nat, costF l <= 12 * sumA l + 10 * l.length
  | [] => Nat.zero_le _
  | a :: l => by
    show 12 * a + 10 + costF l <= 12 * (sumA l + a) + 10 * (l.length + 1)
    rw [<- e_cf a (sumA l) l.length]
    exact Nat.add_le_add_left (costF_sum l) _

theorem e_cp2 (A S p : Nat) : 12 * A + 50 + 41 + (12 * S + 91 * p) = 12 * (S + A) + 91 * (p + 1) := by lib_nat

theorem costP_sum : forall P : List IIns, costP P <= 12 * sumF P + 91 * P.length
  | [] => Nat.zero_le _
  | i :: p => by
    show costF (flds i) + 41 + costP p <= 12 * (sumF p + sumA (flds i)) + 91 * (p.length + 1)
    rw [<- e_cp2 (sumA (flds i)) (sumF p) p.length]
    have h1 : costF (flds i) <= 12 * sumA (flds i) + 50 :=
      Nat.le_trans (costF_sum (flds i)) (Nat.add_le_add_left (Nat.mul_le_mul_left 10 (Found.Pnp1172.len_flds i)) _)
    exact Nat.add_le_add (Nat.add_le_add_right h1 41) (costP_sum p)

theorem w_le (w K a c : Nat) (P : List IIns) : w <= sumF (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) := by
  show w <= sumF (.rdx a c 2 2 2 :: P) + (((((0 + 1) + 1) + 1) + K) + w)
  exact Nat.le_trans (Nat.le_add_left w _) (Nat.le_add_left _ _)

theorem K_le (w K a c : Nat) (P : List IIns) : K <= sumF (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) := by
  show K <= sumF (.rdx a c 2 2 2 :: P) + (((((0 + 1) + 1) + 1) + K) + w)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left K _) (Nat.le_add_right _ w)) (Nat.le_add_left _ _)

end Found.Pnp1178

#print axioms Found.Pnp1178.e_cf
#print axioms Found.Pnp1178.costF_sum
#print axioms Found.Pnp1178.e_cp2
#print axioms Found.Pnp1178.costP_sum
#print axioms Found.Pnp1178.w_le
#print axioms Found.Pnp1178.K_le
