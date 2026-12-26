/-
  T330 piece 2845. found/Pnp2845 -- H67 path (i), piece K6f-23g2a: the constant parameters.
  decide_allF (Pnp2842) has the numeric side conditions
    |pts| 2^k < (E + 1)^(h + 1) with k + 1 = (h + 1) + (h + 1),
    Q 2^kk < pow2 c ^ hh with kk + 1 = hh + hh (Q = number of query bit patterns),
    2 (pow2 c pow2 c 2) E^l <= (E + 1)^l and 2 (pow2 c pow2 c 2) + 1 <= 2^l.
  They hold with the constants c = 3, E = 7, l = 42 (cE, cl: (8/7)^42 > 256), and with h = n when |pts| <= 2^(n+1),
  and hh = B + 1 when Q <= 2^B (cube_lt: len 2^((n+1)+n) < 8^(n+1) for len <= 2^(n+1)). So the only parameters
  that grow are h = n, k = 2n + 1, hh, kk (logarithmic in Q) and the lengths L, t0, M.
    * pw_add, pw_pos, eight_pow, cube_lt, par_E, par_hh, cE, cl.
  CIC dependence: none.
-/
import found.Pnp2844
import lib.Semi
namespace Found.Pnp2845
set_option autoImplicit false
open Found.Pnp9 (pow2)

theorem pw_add (a : Nat) : forall b, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pw_add a b, Found.Owf10.mul_assoc']

theorem pw_pos : forall m, 0 < 2 ^ m
  | 0 => Nat.succ_pos 0
  | m + 1 => by
    show 0 < 2 ^ m * 2
    exact Nat.mul_pos (pw_pos m) (Nat.succ_pos 1)

theorem e8 (a : Nat) : a * a * a * 8 = (a * 2) * (a * 2) * (a * 2) := by lib_nat

theorem eight_pow : forall m, 8 ^ m = 2 ^ m * 2 ^ m * 2 ^ m
  | 0 => rfl
  | m + 1 => by
    show 8 ^ m * 8 = (2 ^ m * 2) * (2 ^ m * 2) * (2 ^ m * 2)
    rw [eight_pow m]
    exact e8 (2 ^ m)

theorem e_dist (x c : Nat) : x * (c * 2) = x * c + x * c := by lib_nat
theorem e_re (a b : Nat) : a * (a * b) = a * a * b := by lib_nat

/-- **len 2^((n+1)+n) < 8^(n+1) when len <= 2^(n+1).** -/
theorem cube_lt (n len : Nat) (hl : len ≤ 2 ^ (n + 1)) : len * 2 ^ ((n + 1) + n) < 8 ^ (n + 1) := by
  rw [pw_add, eight_pow]
  have h1 : len * (2 ^ (n + 1) * 2 ^ n) ≤ 2 ^ (n + 1) * (2 ^ (n + 1) * 2 ^ n) := Nat.mul_le_mul_right _ hl
  have hx : 0 < 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_pos (pw_pos _) (pw_pos _)
  have h2 : 2 ^ (n + 1) * 2 ^ (n + 1) * 2 ^ n < 2 ^ (n + 1) * 2 ^ (n + 1) * 2 ^ (n + 1) := by
    show _ < 2 ^ (n + 1) * 2 ^ (n + 1) * (2 ^ n * 2)
    rw [e_dist]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hx (pw_pos n))
  rw [e_re] at h1
  exact Nat.lt_of_le_of_lt h1 h2

/-- **The point condition with E = 7, h = n, k = 2n + 1.** -/
theorem par_E (n k len : Nat) (hk : k + 1 = (n + 1) + (n + 1)) (hl : len ≤ 2 ^ (n + 1)) :
    len * 2 ^ k < (7 + 1) ^ (n + 1) := by
  have e : k = (n + 1) + n := Nat.succ.inj hk
  rw [e]
  exact cube_lt n len hl

/-- **The query condition with c = 3, hh = B + 1, kk = 2B + 1.** -/
theorem par_hh (B kk Q : Nat) (hk : kk + 1 = (B + 1) + (B + 1)) (hQ : Q ≤ 2 ^ B) : Q * 2 ^ kk < pow2 3 ^ (B + 1) := by
  have e : kk = (B + 1) + B := Nat.succ.inj hk
  rw [e]
  have hB : 2 ^ B ≤ 2 ^ (B + 1) := Nat.le_of_lt (by
    show 2 ^ B < 2 ^ B * 2
    rw [Nat.mul_two]
    exact Nat.lt_add_of_pos_right (pw_pos B))
  exact cube_lt B Q (Nat.le_trans hQ hB)

/-- **The two seed conditions with c = 3, E = 7, l = 42.** -/
theorem cE : 2 * (pow2 3 * pow2 3 * 2) * 7 ^ 42 ≤ (7 + 1) ^ 42 := Nat.le_of_ble_eq_true rfl

theorem cl : 2 * (pow2 3 * pow2 3 * 2) + 1 ≤ 2 ^ 42 := Nat.le_of_ble_eq_true rfl

end Found.Pnp2845

#print axioms Found.Pnp2845.pw_add
#print axioms Found.Pnp2845.pw_pos
#print axioms Found.Pnp2845.e8
#print axioms Found.Pnp2845.eight_pow
#print axioms Found.Pnp2845.e_dist
#print axioms Found.Pnp2845.e_re
#print axioms Found.Pnp2845.cube_lt
#print axioms Found.Pnp2845.par_E
#print axioms Found.Pnp2845.par_hh
#print axioms Found.Pnp2845.cE
#print axioms Found.Pnp2845.cl
