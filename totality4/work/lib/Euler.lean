/-
  lib/Euler.lean — T46 shared library, cycle 20: power laws (CRing), square roots of 1, the easy direction of Euler's criterion.

  K : DetChain.CRing (LibRing.pw):
    pw_add_r, pw_mul_r, mul_pw_r        exponent laws
    sq_eq_one                           in an integral domain y·y = 1 ⇒ y = 1 ∨ y = −1
  𝔽_p (p = 2m + 1 prime, LibMod.znR (2m)):
    euler_pm      x ≠ 0 ⇒ x^m = 1 ∨ x^m = −1
    euler_square  b ≠ 0 ⇒ (b²)^m = 1          (the Legendre symbol of a square is 1)
  (The other direction, −1 for non-squares, comes next via the root count (Poly.roots_lt).)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Fermat

namespace LibEuler
open DetChain LibRing LibMod LibZp

section Pow
variable {R : Type} (K : CRing R)

theorem pw_add_r (a : R) (m : Nat) : ∀ n, pw K a (m + n) = K.mul (pw K a m) (pw K a n)
  | 0 => by show pw K a m = K.mul (pw K a m) K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K a (m + n)) a = K.mul (pw K a m) (K.mul (pw K a n) a)
    rw [pw_add_r a m n]; lib_ring

theorem pw_mul_r (a : R) (m : Nat) : ∀ n, pw K a (m * n) = pw K (pw K a m) n
  | 0 => rfl
  | n + 1 => by
    show pw K a (m * n + m) = K.mul (pw K (pw K a m) n) (pw K a m)
    rw [pw_add_r, pw_mul_r a m n]

theorem mul_pw_r (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [mul_pw_r a b n]; lib_ring

/-- In an integral domain the square roots of 1 are ±1. -/
theorem sq_eq_one (hK : NoZD K) (y : R) (h : K.mul y y = K.one) : y = K.one ∨ y = K.neg K.one := by
  have e : K.mul (sub K y K.one) (K.add y K.one) = K.zero := by
    rw [show K.mul (sub K y K.one) (K.add y K.one) = sub K (K.mul y y) K.one by lib_ring, h]; lib_ring
  cases hK _ _ e with
  | inl h1 => exact Or.inl (LibVieta.sub_zero_eq K _ _ h1)
  | inr h2 => exact Or.inr (neg_unique K _ _ h2)

end Pow

variable (m : Nat)

/-- **Euler (±1).** p = 2m + 1 prime, x ≠ 0 ⇒ x^m = ±1. -/
theorem euler_pm (hp : Prime1 (2 * m)) (x : ZN (2 * m)) (hx : x ≠ (znR (2 * m)).zero) :
    pw (znR (2 * m)) x m = (znR (2 * m)).one ∨ pw (znR (2 * m)) x m = (znR (2 * m)).neg (znR (2 * m)).one := by
  apply sq_eq_one (znR (2 * m)) (zp_noZD (2 * m) hp)
  rw [← pw_add_r, show m + m = 2 * m by lib_nat]
  exact LibFermat.fermat_unit (2 * m) hp x hx

/-- **Squares.** b ≠ 0 ⇒ (b²)^m = 1. -/
theorem euler_square (hp : Prime1 (2 * m)) (b : ZN (2 * m)) (hb : b ≠ (znR (2 * m)).zero) :
    pw (znR (2 * m)) ((znR (2 * m)).mul b b) m = (znR (2 * m)).one := by
  rw [mul_pw_r, ← pw_add_r, show m + m = 2 * m by lib_nat]
  exact LibFermat.fermat_unit (2 * m) hp b hb

/-- Test: in 𝔽_7 (m = 3), 2 = 3² so 2³ = 1; 3 is a non-square so 3³ = 6 = −1. -/
example : (pw (znR 6) (mk 6 2) 3).val = 1 := rfl
example : (pw (znR 6) (mk 6 3) 3).val = 6 := rfl

end LibEuler

#print axioms LibEuler.pw_mul_r
#print axioms LibEuler.sq_eq_one
#print axioms LibEuler.euler_pm
#print axioms LibEuler.euler_square

#print axioms LibEuler.pw_add_r
#print axioms LibEuler.mul_pw_r
