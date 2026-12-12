/-
  T330 piece 202. found/Pnp202 -- a clean exponential form of the Tseitin bound for complete
  graphs: on K_{9(q+1)} every resolution refutation of the Tseitin formula has at least 2^q
  distinct clauses.

    * pw_pos, cancel_l: positive powers and cancelling a positive factor;
    * km_exp2: with n + 1 = 9(q+1), every refutation p of the Tseitin formula of K_{n+1} has
      2^q <= S(p) (from Pnp201.km_size with b = (n+1)q, k = (n+1)(q+1), and
      Owf12.miss_pow: n^{(n+1)q} 2^q <= (n+1)^{(n+1)q}).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp201
import found.Owf12

namespace Found.Pnp202

open Found.Pnp62 (RProof)
open Found.Pnp100 (dd)
open Found.Pnp93 (nodes)
open Found.Pnp197 (ts)
open Found.Pnp200 (Km)

theorem pw_pos (a : Nat) (h : 1 <= a) : forall k, 1 <= a ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    show 1 * 1 <= a ^ k * a
    exact Nat.mul_le_mul (pw_pos a h k) h

theorem cancel_l (c x y : Nat) (hc : 1 <= c) (h : c * x <= c * y) : x <= y := by
  cases Nat.lt_or_ge y x with
  | inr t => exact t
  | inl t =>
    have u : c * y + c <= c * y + 0 := by
      have v := Nat.mul_le_mul_left c t
      rw [Nat.mul_succ] at v
      exact Nat.le_trans v h
    rw [Nat.add_comm (c * y) c, Nat.add_comm (c * y) 0] at u
    exact absurd (Nat.le_trans hc (Found.Pnp99.add_cancel_r' _ u)) (Nat.not_succ_le_zero 0)

theorem k_eq (n q : Nat) : n + (n + 1) * q + 1 = (n + 1) * (q + 1) := by
  rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm (n + 1)]

theorem nine_eq (N r : Nat) : 9 * (N * r) = N * (9 * r) := by
  rw [Nat.mul_comm 9 (N * r), Found.Pnp99.mul_assoc' N r 9, Nat.mul_comm r 9]

theorem n_pos (n q : Nat) (hN : n + 1 = 9 * (q + 1)) : 1 <= n := by
  rw [Nat.mul_succ] at hN
  have t : n = 9 * q + 8 := Nat.succ.inj hN
  rw [t]
  exact Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1 <= 8) (Nat.le_add_left 8 (9 * q))

/-- Tseitin formulas of K_{9(q+1)} need 2^q distinct clauses in resolution. -/
theorem km_exp2 (chi : Nat -> Bool) (n q : Nat) (hN : n + 1 = 9 * (q + 1))
    (p : RProof (ts (Km (n + 1)) chi (n + 1)) []) : 2 ^ q <= (dd (nodes p)).length := by
  have hn := n_pos n q hN
  have hk : n + (n + 1) * q + 1 <= (n + 1) * (q + 1) := Nat.le_of_eq (k_eq n q)
  have h9 : 9 * ((n + 1) * (q + 1)) <= (n + 1) * (n + 1) := by
    rw [nine_eq, ← hN]
    exact Nat.le_refl _
  have t := Found.Pnp201.km_size chi n ((n + 1) * q) ((n + 1) * (q + 1)) hn hk h9 p
  -- (n(n+1))^b <= S (n n)^b
  have e1 : (n * n + n) ^ ((n + 1) * q) = n ^ ((n + 1) * q) * (n + 1) ^ ((n + 1) * q) := by
    rw [← Found.Owf12.mul_pow', Nat.mul_succ]
  have e2 : (n * n) ^ ((n + 1) * q) = n ^ ((n + 1) * q) * n ^ ((n + 1) * q) := Found.Owf12.mul_pow' n n _
  rw [e1, e2] at t
  -- cancel one n^b
  have t2 : n ^ ((n + 1) * q) * (n + 1) ^ ((n + 1) * q) <=
      n ^ ((n + 1) * q) * ((dd (nodes p)).length * n ^ ((n + 1) * q)) := by
    rw [← Found.Pnp99.mul_assoc', Nat.mul_comm (n ^ ((n + 1) * q)) (dd (nodes p)).length,
      Found.Pnp99.mul_assoc']
    exact t
  have t3 := cancel_l _ _ _ (pw_pos n hn _) t2
  have m := Found.Owf12.miss_pow n q
  have t4 : n ^ ((n + 1) * q) * 2 ^ q <= n ^ ((n + 1) * q) * (dd (nodes p)).length := by
    rw [Nat.mul_comm (n ^ ((n + 1) * q)) (dd (nodes p)).length]
    exact Nat.le_trans m t3
  exact cancel_l _ _ _ (pw_pos n hn _) t4

end Found.Pnp202

#print axioms Found.Pnp202.pw_pos
#print axioms Found.Pnp202.cancel_l
#print axioms Found.Pnp202.k_eq
#print axioms Found.Pnp202.nine_eq
#print axioms Found.Pnp202.n_pos
#print axioms Found.Pnp202.km_exp2
