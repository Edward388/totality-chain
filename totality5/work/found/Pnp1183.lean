/-
  T330 piece 1183. found/Pnp1183 -- bounds of the form Z^a X (route (a)-2, PNP_MAP note 91 progress
  14, step (s4a): the costs of the simulation are linear in the budget T, so each is bounded by
  pw Z a * X with X = T + 1 >= 1; these rules (lift, raise, sum, products with one factor carrying
  X) and the numeral rule c <= 2^k <= Z^k let a generator turn any cost expression into such a
  bound by a proof term).

  pw_base, zb_numk, zx_lift, zx_up, zx_add, zx_mul01, zx_mul10.
    * pw_base, zb_numk, zx_lift, zx_up, zx_add, zx_mul01, zx_mul10.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1179

namespace Found.Pnp1183

open Found.Pnp1179 (pw pw_add pw_mono zb_up e_pa)

theorem pw_base (a b : Nat) (h : a <= b) : forall k, pw a k <= pw b k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul h (pw_base a b h k)

/-- A numeral below 2^k is below Z^k when Z >= 2 (the first inequality is checked by computation). -/
theorem zb_numk (z c k : Nat) (hz : 2 <= z) (hc : Nat.ble c (pw 2 k) = true) : c <= pw z k :=
  Nat.le_trans (Nat.le_of_ble_eq_true hc) (pw_base 2 z hz k)

theorem zx_lift (z X e a : Nat) (hX : 1 <= X) (h : e <= pw z a) : e <= pw z a * X :=
  Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hX))

theorem zx_up (z X : Nat) (hz : 1 <= z) (e i d : Nat) (h : e <= pw z i * X) : e <= pw z (i + d) * X :=
  Nat.le_trans h (Nat.mul_le_mul_right X (pw_mono z hz i d))

theorem e_two2 (p : Nat) : p + p = 2 * p := by lib_nat

theorem e_two3 (p X : Nat) : p * X + p * X = 2 * p * X := by lib_nat

theorem zx_add (z X : Nat) (hz : 2 <= z) (a b k : Nat) (ha : a <= pw z k * X) (hb : b <= pw z k * X) :
    a + b <= pw z (k + 1) * X := by
  refine Nat.le_trans (Nat.add_le_add ha hb) ?_
  rw [e_two3 (pw z k) X]
  exact Nat.mul_le_mul_right X (Nat.mul_le_mul_right _ hz)

theorem e_m3 (p q X : Nat) : p * (q * X) = p * q * X := by lib_nat

theorem e_m4 (p q X : Nat) : p * X * q = p * q * X := by lib_nat

theorem zx_mul01 (z X a b i j : Nat) (ha : a <= pw z i) (hb : b <= pw z j * X) : a * b <= pw z (i + j) * X := by
  rw [<- pw_add z i j, <- e_m3]
  exact Nat.mul_le_mul ha hb

theorem zx_mul10 (z X a b i j : Nat) (ha : a <= pw z i * X) (hb : b <= pw z j) : a * b <= pw z (i + j) * X := by
  rw [<- pw_add z i j, <- e_m4]
  exact Nat.mul_le_mul ha hb

end Found.Pnp1183

#print axioms Found.Pnp1183.pw_base
#print axioms Found.Pnp1183.zb_numk
#print axioms Found.Pnp1183.zx_lift
#print axioms Found.Pnp1183.zx_up
#print axioms Found.Pnp1183.e_two2
#print axioms Found.Pnp1183.e_two3
#print axioms Found.Pnp1183.zx_add
#print axioms Found.Pnp1183.e_m3
#print axioms Found.Pnp1183.e_m4
#print axioms Found.Pnp1183.zx_mul01
#print axioms Found.Pnp1183.zx_mul10
