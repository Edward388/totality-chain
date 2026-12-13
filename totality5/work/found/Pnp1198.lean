/-
  T330 piece 1198. found/Pnp1198 -- bounds of the form c Z^k X (route (a)-2, PNP_MAP note 91
  progress 15, step (s4a): the rules of Pnp1183 lose a factor Z at every sum; carrying a numeral
  coefficient c instead keeps the exponent at the degree of the expression: sums add coefficients at
  a common exponent, products multiply them, and at the end c Z^k X <= Z^(k + j) X once c <= 2^j.
  The numeral arithmetic is checked by computation (rfl) in the generated proofs).

  cz_num, cz_lift, cz_up, cz_add, cz_mul01, cz_mul10, cz_mul00, cz_up0, cz_add0, cz_fin.
    * cz_num, cz_lift, cz_up, cz_up0, cz_add, cz_add0, cz_mul00, cz_mul01, cz_mul10, cz_fin.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1183

namespace Found.Pnp1198

open Found.Pnp1179 (pw pw_add pw_mono)

theorem cz_num (z c : Nat) : c <= c * pw z 0 := Nat.le_of_eq (Nat.mul_one c).symm

theorem cz_lift (z X e c a : Nat) (hX : 1 <= X) (h : e <= c * pw z a) : e <= c * pw z a * X :=
  Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hX))

theorem cz_up0 (z : Nat) (hz : 1 <= z) (e c i d : Nat) (h : e <= c * pw z i) : e <= c * pw z (i + d) :=
  Nat.le_trans h (Nat.mul_le_mul_left c (pw_mono z hz i d))

theorem cz_up (z X : Nat) (hz : 1 <= z) (e c i d : Nat) (h : e <= c * pw z i * X) : e <= c * pw z (i + d) * X :=
  Nat.le_trans h (Nat.mul_le_mul_right X (Nat.mul_le_mul_left c (pw_mono z hz i d)))

theorem e_add0 (c1 c2 p : Nat) : c1 * p + c2 * p = (c1 + c2) * p := by lib_nat

theorem e_add1 (c1 c2 p X : Nat) : c1 * p * X + c2 * p * X = (c1 + c2) * p * X := by lib_nat

theorem cz_add0 (z a b c1 c2 c3 k : Nat) (he : c1 + c2 = c3) (ha : a <= c1 * pw z k) (hb : b <= c2 * pw z k) :
    a + b <= c3 * pw z k := by
  rw [<- he, <- e_add0]
  exact Nat.add_le_add ha hb

theorem cz_add (z X a b c1 c2 c3 k : Nat) (he : c1 + c2 = c3) (ha : a <= c1 * pw z k * X) (hb : b <= c2 * pw z k * X) :
    a + b <= c3 * pw z k * X := by
  rw [<- he, <- e_add1]
  exact Nat.add_le_add ha hb

theorem e_m00 (c1 c2 p q : Nat) : c1 * p * (c2 * q) = c1 * c2 * (p * q) := by lib_nat

theorem e_m01 (c1 c2 p q X : Nat) : c1 * p * (c2 * q * X) = c1 * c2 * (p * q) * X := by lib_nat

theorem e_m10 (c1 c2 p q X : Nat) : c1 * p * X * (c2 * q) = c1 * c2 * (p * q) * X := by lib_nat

theorem cz_mul00 (z a b c1 c2 c3 i j : Nat) (he : c1 * c2 = c3) (ha : a <= c1 * pw z i) (hb : b <= c2 * pw z j) :
    a * b <= c3 * pw z (i + j) := by
  rw [<- he, <- pw_add, <- e_m00]
  exact Nat.mul_le_mul ha hb

theorem cz_mul01 (z X a b c1 c2 c3 i j : Nat) (he : c1 * c2 = c3) (ha : a <= c1 * pw z i) (hb : b <= c2 * pw z j * X) :
    a * b <= c3 * pw z (i + j) * X := by
  rw [<- he, <- pw_add, <- e_m01]
  exact Nat.mul_le_mul ha hb

theorem cz_mul10 (z X a b c1 c2 c3 i j : Nat) (he : c1 * c2 = c3) (ha : a <= c1 * pw z i * X) (hb : b <= c2 * pw z j) :
    a * b <= c3 * pw z (i + j) * X := by
  rw [<- he, <- pw_add, <- e_m10]
  exact Nat.mul_le_mul ha hb

/-- The coefficient is absorbed into the power once it is at most 2^j. -/
theorem cz_fin (z X e c k j : Nat) (hz : 2 <= z) (hc : Nat.ble c (pw 2 j) = true) (h : e <= c * pw z k * X) :
    e <= pw z (j + k) * X := by
  refine Nat.le_trans h ?_
  rw [<- pw_add]
  exact Nat.mul_le_mul_right X (Nat.mul_le_mul_right _ (Found.Pnp1183.zb_numk z c j hz hc))

end Found.Pnp1198

#print axioms Found.Pnp1198.cz_num
#print axioms Found.Pnp1198.cz_lift
#print axioms Found.Pnp1198.cz_up0
#print axioms Found.Pnp1198.cz_up
#print axioms Found.Pnp1198.e_add0
#print axioms Found.Pnp1198.e_add1
#print axioms Found.Pnp1198.cz_add0
#print axioms Found.Pnp1198.cz_add
#print axioms Found.Pnp1198.e_m00
#print axioms Found.Pnp1198.e_m01
#print axioms Found.Pnp1198.e_m10
#print axioms Found.Pnp1198.cz_mul00
#print axioms Found.Pnp1198.cz_mul01
#print axioms Found.Pnp1198.cz_mul10
#print axioms Found.Pnp1198.cz_fin
