/-
  lang/Euc5Perm — T49 (general α at ℓ = 5, step 5): **five points, one in each fifth**: if W_a = a·n + e_a with
  0 ≤ e_a < n (a = 0..4) and W_a + D_ab = W_b (a < b), then Σ_{a<b} D_ab² < 100 n² (each D_ab < (b − a + 1)n, and
  Σ (5 − d)(d + 1)² = 100).
    sq_lt, pair_lt, perm_sum
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lib.Semi
import lang.FermatUnique

namespace Euc5Perm

theorem sq_lt (D M : Nat) (h : D < M) : D * D < M * M :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => by
    rw [← hk, show (D + 1 + k) * (D + 1 + k) = D * D + (k + 1) * (D + D + k + 1) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.zero_lt_succ k) (Nat.zero_lt_succ _))

theorem pair_lt (n a g ea eb D : Nat) (heb : eb < n) (hD : a * n + ea + D = (a + g) * n + eb) : D < (g + 1) * n := by
  have h1 : ea + D = g * n + eb := FermatUnique.add_cancel (a * n) _ _ (by
    rw [show a * n + (ea + D) = a * n + ea + D by lib_nat, hD]; lib_nat)
  have h2 : D ≤ g * n + eb := by rw [← h1]; exact Nat.le_add_left D ea
  have h3 : g * n + eb < (g + 1) * n := by
    rw [show (g + 1) * n = g * n + n by lib_nat]
    exact Nat.add_lt_add_left heb (g * n)
  exact Nat.lt_of_le_of_lt h2 h3

theorem perm_sum (n e0 e1 e2 e3 e4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 : Nat) (he1 : e1 < n) (he2 : e2 < n) (he3 : e3 < n) (he4 : e4 < n)
    (h01 : 0 * n + e0 + d01 = (0 + 1) * n + e1) (h02 : 0 * n + e0 + d02 = (0 + 2) * n + e2) (h03 : 0 * n + e0 + d03 = (0 + 3) * n + e3) (h04 : 0 * n + e0 + d04 = (0 + 4) * n + e4) (h12 : 1 * n + e1 + d12 = (1 + 1) * n + e2) (h13 : 1 * n + e1 + d13 = (1 + 2) * n + e3) (h14 : 1 * n + e1 + d14 = (1 + 3) * n + e4) (h23 : 2 * n + e2 + d23 = (2 + 1) * n + e3) (h24 : 2 * n + e2 + d24 = (2 + 2) * n + e4) (h34 : 3 * n + e3 + d34 = (3 + 1) * n + e4) :
    d01 * d01 + d02 * d02 + d03 * d03 + d04 * d04 + d12 * d12 + d13 * d13 + d14 * d14 + d23 * d23 + d24 * d24 + d34 * d34 < 100 * (n * n) := by
  have key : d01 * d01 + d02 * d02 + d03 * d03 + d04 * d04 + d12 * d12 + d13 * d13 + d14 * d14 + d23 * d23 + d24 * d24 + d34 * d34 < (1 + 1) * n * ((1 + 1) * n) + (2 + 1) * n * ((2 + 1) * n) + (3 + 1) * n * ((3 + 1) * n) + (4 + 1) * n * ((4 + 1) * n) + (1 + 1) * n * ((1 + 1) * n) + (2 + 1) * n * ((2 + 1) * n) + (3 + 1) * n * ((3 + 1) * n) + (1 + 1) * n * ((1 + 1) * n) + (2 + 1) * n * ((2 + 1) * n) + (1 + 1) * n * ((1 + 1) * n) := by
    exact (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (sq_lt _ _ (pair_lt n 0 1 e0 e1 d01 he1 h01)) (sq_lt _ _ (pair_lt n 0 2 e0 e2 d02 he2 h02))) (sq_lt _ _ (pair_lt n 0 3 e0 e3 d03 he3 h03))) (sq_lt _ _ (pair_lt n 0 4 e0 e4 d04 he4 h04))) (sq_lt _ _ (pair_lt n 1 1 e1 e2 d12 he2 h12))) (sq_lt _ _ (pair_lt n 1 2 e1 e3 d13 he3 h13))) (sq_lt _ _ (pair_lt n 1 3 e1 e4 d14 he4 h14))) (sq_lt _ _ (pair_lt n 2 1 e2 e3 d23 he3 h23))) (sq_lt _ _ (pair_lt n 2 2 e2 e4 d24 he4 h24))) (sq_lt _ _ (pair_lt n 3 1 e3 e4 d34 he4 h34)))
  rw [show (1 + 1) * n * ((1 + 1) * n) + (2 + 1) * n * ((2 + 1) * n) + (3 + 1) * n * ((3 + 1) * n) + (4 + 1) * n * ((4 + 1) * n) + (1 + 1) * n * ((1 + 1) * n) + (2 + 1) * n * ((2 + 1) * n) + (3 + 1) * n * ((3 + 1) * n) + (1 + 1) * n * ((1 + 1) * n) + (2 + 1) * n * ((2 + 1) * n) + (1 + 1) * n * ((1 + 1) * n) = 100 * (n * n) by lib_nat] at key
  exact key

end Euc5Perm

#print axioms Euc5Perm.sq_lt
#print axioms Euc5Perm.pair_lt
#print axioms Euc5Perm.perm_sum
