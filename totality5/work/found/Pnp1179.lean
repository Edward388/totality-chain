/-
  T330 piece 1179. found/Pnp1179 -- bounds by powers of one number (route (a)-2, PNP_MAP note 91
  progress 13, step (s4a): every per-step cost of the universal check is built from +, * and
  numerals over the program quantities; with Z at least every numeral used and at least 2, each such
  expression is at most a power pw Z k, by the rules below; the pre-check spends Z^m T for one fixed
  m, so the simulation fits in the budget for every program).

  pw: powers. pw_add, pw_mono, zb_num, zb_atom, zb_add, zb_mul, zb_up: the rules.
    * pw; pw_add, pw_pos, pw_mono, zb_num, zb_add, zb_mul, zb_up, zb_add1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1178

namespace Found.Pnp1179

def pw (z : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => z * pw z k

theorem e_pa (z p q : Nat) : z * p * q = z * (p * q) := by lib_nat

theorem pw_add (z i : Nat) : forall j, pw z i * pw z j = pw z (i + j)
  | 0 => by show pw z i * 1 = pw z i; exact Nat.mul_one _
  | j + 1 => by
    show pw z i * (z * pw z j) = z * pw z (i + j)
    rw [<- pw_add z i j]
    lib_nat

theorem pw_pos (z : Nat) (hz : 1 <= z) : forall k, 1 <= pw z k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (pw_pos z hz k) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hz))

theorem pw_step (z : Nat) (hz : 1 <= z) (k : Nat) : pw z k <= pw z (k + 1) :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hz)

theorem pw_mono (z : Nat) (hz : 1 <= z) (i : Nat) : forall d, pw z i <= pw z (i + d)
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (pw_mono z hz i d) (pw_step z hz (i + d))

/-- A numeral at most z is at most z^1. -/
theorem zb_num (z c : Nat) (h : c <= z) : c <= pw z 1 := by
  show c <= z * 1
  rw [Nat.mul_one]; exact h

/-- Raising the exponent. -/
theorem zb_up (z : Nat) (hz : 1 <= z) (a i d : Nat) (h : a <= pw z i) : a <= pw z (i + d) :=
  Nat.le_trans h (pw_mono z hz i d)

theorem zb_mul (z a b i j : Nat) (ha : a <= pw z i) (hb : b <= pw z j) : a * b <= pw z (i + j) := by
  rw [<- pw_add z i j]
  exact Nat.mul_le_mul ha hb

theorem e_two (p : Nat) : p + p = 2 * p := by lib_nat

/-- Two terms below z^k: the sum is below z^(k+1) when z >= 2. -/
theorem zb_add (z : Nat) (hz : 2 <= z) (a b k : Nat) (ha : a <= pw z k) (hb : b <= pw z k) : a + b <= pw z (k + 1) := by
  refine Nat.le_trans (Nat.add_le_add ha hb) ?_
  rw [e_two]
  exact Nat.mul_le_mul_right _ hz

/-- One term below z^k and a numeral below z: the sum is below z^(k+1) when k >= 1. -/
theorem zb_add1 (z : Nat) (hz : 2 <= z) (a c k : Nat) (ha : a <= pw z (k + 1)) (hc : c <= z) : a + c <= pw z (k + 2) := by
  have h1 : c <= pw z (1 + k) := zb_up z (Nat.le_trans (Nat.le_succ 1) hz) c 1 k (zb_num z c hc)
  rw [Nat.add_comm 1 k] at h1
  exact zb_add z hz a c (k + 1) ha h1

end Found.Pnp1179

#print axioms Found.Pnp1179.e_pa
#print axioms Found.Pnp1179.pw_add
#print axioms Found.Pnp1179.pw_pos
#print axioms Found.Pnp1179.pw_step
#print axioms Found.Pnp1179.pw_mono
#print axioms Found.Pnp1179.zb_num
#print axioms Found.Pnp1179.zb_up
#print axioms Found.Pnp1179.zb_mul
#print axioms Found.Pnp1179.e_two
#print axioms Found.Pnp1179.zb_add
#print axioms Found.Pnp1179.zb_add1
