/-
  T330 piece 3535. found/Pnp3535 -- chain 3, step c5d-13w: the state code bound HC as a polynomial.
  HC cG cB M J = 2 cG + 2 cB + (J + 2)(12 M + 6) + 6 (hc_eq), so when cG, cB, M, J are all at most X and 1 <= X it is
  at most 64 X^2 (hc_le).
    * hc_eq, hc_poly, hc_le.
  CIC dependence: none.
-/
import found.Pnp3533
import found.Pnp3339
import lib.Semi
namespace Found.Pnp3535
set_option autoImplicit false
open Found.Pnp3533 (HC)

theorem hc_eq (cG cB M J : Nat) : HC cG cB M J = 2 * cG + 2 * cB + (J + 2) * (12 * M + 6) + 6 := by
  show cG + cG + 2 + (cB + cB + 2 + ((6 * M + 2) + (6 * M + 2) + 2 + ((6 * M + 2) + (6 * M + 2) + 2 +
    (J * ((6 * M + 2) + (6 * M + 2) + 2) + 2)))) = 2 * cG + 2 * cB + (J + 2) * (12 * M + 6) + 6
  lib_nat

theorem hc_poly (X : Nat) : 2 * X + 2 * X + (X + 2) * (12 * X + 6) + 6 = 12 * (X * X) + 34 * X + 18 := by
  lib_nat

/-- **HC is at most 64 X^2.** -/
theorem hc_le (cG cB M J X : Nat) (h1 : 1 <= X) (hG : cG <= X) (hB : cB <= X) (hM : M <= X) (hJ : J <= X) :
    HC cG cB M J <= 64 * (X * X) := by
  rw [hc_eq]
  have a : 2 * cG + 2 * cB + (J + 2) * (12 * M + 6) + 6 <= 2 * X + 2 * X + (X + 2) * (12 * X + 6) + 6 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hG) (Nat.mul_le_mul_left 2 hB))
      (Nat.mul_le_mul (Nat.add_le_add_right hJ 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hM) 6))) 6
  rw [hc_poly] at a
  have x1 : X <= X * X := Found.Pnp3339.le_mul_l X X h1
  have x2 : 1 <= X * X := Nat.le_trans h1 x1
  have b : 12 * (X * X) + 34 * X + 18 <= 12 * (X * X) + 34 * (X * X) + 18 * (X * X) :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 34 x1) _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 18).symm) (Nat.mul_le_mul_left 18 x2))
  have e : 12 * (X * X) + 34 * (X * X) + 18 * (X * X) = 64 * (X * X) := by lib_nat
  exact Nat.le_trans a (Nat.le_trans b (Nat.le_of_eq e))

end Found.Pnp3535

#print axioms Found.Pnp3535.hc_eq
#print axioms Found.Pnp3535.hc_poly
#print axioms Found.Pnp3535.hc_le
