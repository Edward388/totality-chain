/-
  T330 piece 203. found/Pnp203 -- an exponential-in-the-variables bound for Tseitin formulas of
  complete graphs: on K_{18r+1} every resolution refutation has at least 2^{r r} distinct
  clauses (the graph has 9r(18r+1) edge variables).

  The Ben-Sasson--Wigderson threshold is taken as D = (18r+1) r (larger than the degree 18r),
  with k = (18r+1)(2r), b = 18 r r, c = 17 D, and Owf12.miss_pow for a = 17, j = r r.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp202

namespace Found.Pnp203

open Found.Pnp62 (RProof)
open Found.Pnp100 (dd)
open Found.Pnp93 (nodes)
open Found.Pnp197 (ts)
open Found.Pnp198 (degL)
open Found.Pnp200 (Km km_noloop km_conn deg_km)
open Found.Pnp202 (pw_pos cancel_l)

theorem mul_comm3 (x y z : Nat) : x * (y * z) = y * (x * z) := by
  rw [← Found.Pnp99.mul_assoc', Nat.mul_comm x y, Found.Pnp99.mul_assoc']

theorem hdc (n r : Nat) (hn : n = 18 * r) : (n + 1) * r + 17 * ((n + 1) * r) = n * n + n := by
  have a : (n + 1) * r + 17 * ((n + 1) * r) = 18 * ((n + 1) * r) := by
    rw [Nat.add_comm]
    exact (Nat.succ_mul 17 ((n + 1) * r)).symm
  rw [a, mul_comm3, ← hn, Nat.succ_mul]

theorem hdeg (n r : Nat) (hn : n = 18 * r) (hr : 1 <= r) (u : Nat) (hu : u < n + 1) :
    degL u (Km (n + 1)) <= (n + 1) * r := by
  have e : degL u (Km (n + 1)) = n := Nat.succ.inj ((deg_km (n + 1) u).1 hu)
  rw [e]
  have h18 : 18 <= n + 1 := by
    rw [hn]
    exact Nat.le_succ_of_le (Nat.mul_le_mul_left 18 hr)
  have t : 18 * r <= (n + 1) * r := Nat.mul_le_mul_right r h18
  rw [← hn] at t
  exact t

theorem h9 (n r : Nat) (hn : n = 18 * r) : 9 * ((n + 1) * (2 * r)) <= (n + 1) * (n + 1) := by
  rw [mul_comm3, ← Found.Pnp99.mul_assoc' 9 2 r]
  have e : 9 * 2 * r = n := by rw [hn]
  rw [e]
  exact Nat.mul_le_mul_left (n + 1) (Nat.le_succ n)

theorem hk (n r : Nat) (hn : n = 18 * r) (hr : 1 <= r) :
    (n + 1) * r + 18 * (r * r) + 1 <= (n + 1) * (2 * r) := by
  rw [Nat.two_mul, Nat.mul_add, Nat.add_assoc]
  apply Nat.add_le_add_left
  have e : (n + 1) * r = 18 * (r * r) + r := by
    rw [Nat.succ_mul, hn, Found.Pnp99.mul_assoc']
  rw [e]
  exact Nat.add_le_add_left hr _

/-- Tseitin formulas of K_{18r+1} need 2^{r r} distinct clauses in resolution. -/
theorem km_quad (chi : Nat -> Bool) (n r : Nat) (hn : n = 18 * r) (hr : 1 <= r)
    (p : RProof (ts (Km (n + 1)) chi (n + 1)) []) : 2 ^ (r * r) <= (dd (nodes p)).length := by
  have hm : 2 <= n + 1 := by
    rw [hn]
    exact Nat.succ_le_succ (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1 <= 18) (Nat.mul_le_mul_left 18 hr))
  have hdc' : (n + 1) * r + 17 * ((n + 1) * r) = (Km (n + 1)).length + (Km (n + 1)).length := by
    rw [Found.Pnp201.len_km2, hdc n r hn]
  have t := Found.Pnp199.ts_size_in (Km (n + 1)) chi (n + 1) ((n + 1) * r) (17 * ((n + 1) * r))
    (18 * (r * r)) ((n + 1) * (2 * r)) hdc' (hdeg n r hn hr) (km_noloop (n + 1))
    (fun t ht => km_conn (n + 1) t ht) hm (Found.Pnp201.km_exp (n + 1) _ (h9 n r hn)) (hk n r hn hr) p
  rw [Found.Pnp201.len_km2, ← hdc n r hn] at t
  have e18 : (n + 1) * r + 17 * ((n + 1) * r) = 18 * ((n + 1) * r) := by
    rw [Nat.add_comm]
    exact (Nat.succ_mul 17 ((n + 1) * r)).symm
  rw [e18, Found.Owf12.mul_pow' 18 ((n + 1) * r), Found.Owf12.mul_pow' 17 ((n + 1) * r)] at t
  -- t : 18^b D^b <= S (17^b D^b)
  have hD : 1 <= (n + 1) * r := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) hr
  have mp : 17 ^ (18 * (r * r)) * 2 ^ (r * r) <= 18 ^ (18 * (r * r)) := Found.Owf12.miss_pow 17 (r * r)
  have u := Nat.mul_le_mul_right (((n + 1) * r) ^ (18 * (r * r))) mp
  have P1 : 1 <= 17 ^ (18 * (r * r)) * ((n + 1) * r) ^ (18 * (r * r)) :=
    Nat.mul_le_mul (pw_pos 17 (Nat.le_of_ble_eq_true rfl) _) (pw_pos _ hD _)
  apply cancel_l _ _ _ P1
  have l : 17 ^ (18 * (r * r)) * ((n + 1) * r) ^ (18 * (r * r)) * 2 ^ (r * r) =
      17 ^ (18 * (r * r)) * 2 ^ (r * r) * ((n + 1) * r) ^ (18 * (r * r)) := by
    rw [Found.Pnp99.mul_assoc', Found.Pnp99.mul_assoc', Nat.mul_comm (((n + 1) * r) ^ (18 * (r * r)))]
  rw [l, Nat.mul_comm (17 ^ (18 * (r * r)) * ((n + 1) * r) ^ (18 * (r * r)))]
  exact Nat.le_trans u t

end Found.Pnp203

#print axioms Found.Pnp203.mul_comm3
#print axioms Found.Pnp203.hdc
#print axioms Found.Pnp203.hdeg
#print axioms Found.Pnp203.h9
#print axioms Found.Pnp203.hk
#print axioms Found.Pnp203.km_quad
