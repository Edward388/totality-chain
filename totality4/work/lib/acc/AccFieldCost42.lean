/-
  lib/acc/AccFieldCost42.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F42: bit-length
  bookkeeping for the condition "build cost ≤ 2^n'" of sat_save_pow (AccFieldCost41). Writing x ≤ 2^a as a bit bound,
      x ≤ 2^a, y ≤ 2^b ⇒ x·y ≤ 2^(a+b)                                                          (b_mul)
      x ≤ 2^a, y ≤ 2^a ⇒ x + y ≤ 2^(a+1)                                                          (b_add)
      x ≤ 2^a ⇒ x^n ≤ 2^(a·n)                                                                    (b_pow)
      a ≤ a' ⇒ 2^a ≤ 2^a',  x ≤ 2^(depth x)                                                      (b_mono, b_depth)
  so a closed form built from products, sums and powers gets an explicit bit bound term by term.
    pow2_add, pow_mul2, b_mul, b_add, b_pow, b_mono, b_depth, b_one
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost41

namespace LibAccFieldCost42
open LibAccAmpDepth LibAccFieldCost23

theorem pow2_add (a : Nat) : ∀ b, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pow2_add a b]; generalize 2 ^ a = x; generalize 2 ^ b = y; lib_nat

theorem pow_mul2 (x a : Nat) : ∀ n, (x ^ a) ^ n = x ^ (a * n)
  | 0 => rfl
  | n + 1 => by
    show (x ^ a) ^ n * x ^ a = x ^ (a * n + a)
    rw [pow_mul2 x a n, LibAccB3Cube.pow_add' x (a * n) a]

theorem b_mul {x y a b : Nat} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow2_add]; exact Nat.mul_le_mul hx hy

theorem b_add {x y a : Nat} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) : x + y ≤ 2 ^ (a + 1) := by
  show x + y ≤ 2 ^ a * 2
  have e : 2 ^ a * 2 = 2 ^ a + 2 ^ a := by generalize 2 ^ a = z; lib_nat
  rw [e]; exact Nat.add_le_add hx hy

theorem b_pow {x a : Nat} (hx : x ≤ 2 ^ a) (n : Nat) : x ^ n ≤ 2 ^ (a * n) := by
  rw [← pow_mul2]; exact LibAccFieldCost2.pow_base' hx n

theorem b_mono {x a a' : Nat} (hx : x ≤ 2 ^ a) (h : a ≤ a') : x ≤ 2 ^ a' := Nat.le_trans hx (pow2_mono h)

theorem b_depth (x : Nat) : x ≤ 2 ^ depth x := Nat.le_of_lt (depth_spec x)

theorem b_one : 1 ≤ 2 ^ 0 := Nat.le_refl 1

end LibAccFieldCost42

#print axioms LibAccFieldCost42.pow2_add
#print axioms LibAccFieldCost42.pow_mul2
#print axioms LibAccFieldCost42.b_mul
#print axioms LibAccFieldCost42.b_add
#print axioms LibAccFieldCost42.b_pow
#print axioms LibAccFieldCost42.b_mono
#print axioms LibAccFieldCost42.b_depth
#print axioms LibAccFieldCost42.b_one
