/-
  lib/acc/AccClosedArith.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, B3 closed form): Nat arithmetic
  for closed-form size bounds. Monotonicity of powers in the exponent (pw_le_r), (a^m)^n = a^(m n) (pow_mul'),
  minimality of depth (depth_min: y < 2^z ⇒ depth y ≤ z), depth of a power (pow_lt_depth), sqNat m j = m^(2^j)
  (sqNat_pow), and the calculus of bounds by powers of one number A ≥ 2: products, powers, sums and larger
  exponents of bounds x ≤ A^a stay bounds (aMul, aPow, aAdd, aMono).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixedField

namespace LibAccClosedArith
open LibAccFqLayer LibAccB3Cube LibAccUnionL LibAccAmpDepth LibAccEvalI

theorem one_le_pow {a : Nat} (h : 1 ≤ a) : ∀ n, 1 ≤ a ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (one_le_pow h n) h

theorem pw_le_r {a : Nat} (h : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) : a ^ m ≤ a ^ n :=
  match Nat.le.dest hmn with
  | ⟨d, hd⟩ => by
    rw [← hd, pow_add']
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (one_le_pow h d))

theorem pow_mul' (a m : Nat) : ∀ n, (a ^ m) ^ n = a ^ (m * n)
  | 0 => rfl
  | n + 1 => by
    show (a ^ m) ^ n * a ^ m = a ^ (m * (n + 1))
    rw [pow_mul' a m n, ← pow_add']
    exact congrArg (fun e => a ^ e) (by lib_nat)

theorem two_pow_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl h' => h'
  | .inr h' => absurd (Nat.lt_of_lt_of_le h (pw_le_r (Nat.le_succ 1) h')) (Nat.lt_irrefl _)

/-- **Minimality of depth.** -/
theorem depth_min {y z : Nat} (h : y < 2 ^ z) : depth y ≤ z := by
  have h1 := depth_le y
  have h2 : 2 * y + 1 < 2 ^ (z + 1) := by
    show 2 * y + 1 < 2 ^ z * 2
    have e : 2 * y + 1 + 1 = (y + 1) * 2 := by lib_nat
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * y + 1)) (Nat.le_of_eq e)) (Nat.mul_le_mul_right 2 h)
  exact Nat.le_of_lt_succ (two_pow_lt (Nat.lt_of_le_of_lt h1 h2))

theorem depth_pos {y : Nat} (h : 1 ≤ y) : 1 ≤ depth y :=
  match Nat.lt_or_ge (depth y) 1 with
  | .inr h' => h'
  | .inl h' => by
    have e : depth y = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h') (Nat.zero_le _)
    have hs := depth_spec y
    rw [e] at hs
    exact absurd (Nat.lt_of_lt_of_le hs h) (Nat.lt_irrefl _)

theorem le_pow_depth (y : Nat) : y ≤ 2 ^ depth y := Nat.le_of_lt (depth_spec y)

/-- x ≤ 2^a gives x^n ≤ 2^(a n). -/
theorem pow_le_two (x a n : Nat) (h : x ≤ 2 ^ a) : x ^ n ≤ 2 ^ (a * n) :=
  Nat.le_trans (pow_le h n) (Nat.le_of_eq (pow_mul' 2 a n))

/-- the depth of a power. -/
theorem pow_lt_depth (x n : Nat) : depth (x ^ n) ≤ depth x * n + 1 := by
  apply depth_min
  have h := pow_le_two x (depth x) n (le_pow_depth x)
  have hP := pow_pos' (Nat.zero_lt_succ 1) (depth x * n)
  have e : 2 ^ (depth x * n + 1) = 2 ^ (depth x * n) + 2 ^ (depth x * n) := by
    show 2 ^ (depth x * n) * 2 = _; generalize 2 ^ (depth x * n) = P; lib_nat
  rw [e]; exact Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right hP)

theorem sqNat_pow (m : Nat) : ∀ j, sqNat m j = m ^ (2 ^ j)
  | 0 => by show m = 1 * m; exact (Nat.one_mul m).symm
  | j + 1 => by
    show sqNat m j * sqNat m j = m ^ (2 ^ j * 2)
    rw [sqNat_pow m j, ← pow_add']
    exact congrArg (fun e => m ^ e) (by lib_nat)

/-! ## Bounds by powers of one number A. -/

theorem aMul {A x y a b : Nat} (hx : x ≤ A ^ a) (hy : y ≤ A ^ b) : x * y ≤ A ^ (a + b) :=
  Nat.le_trans (Nat.mul_le_mul hx hy) (Nat.le_of_eq (pow_add' A a b).symm)

theorem aPow {A x a : Nat} (hx : x ≤ A ^ a) (r : Nat) : x ^ r ≤ A ^ (a * r) :=
  Nat.le_trans (pow_le hx r) (Nat.le_of_eq (pow_mul' A a r))

theorem aAdd {A x y a : Nat} (hA : 2 ≤ A) (hx : x ≤ A ^ a) (hy : y ≤ A ^ a) : x + y ≤ A ^ (a + 1) := by
  have h1 : x + y ≤ A ^ a * 2 := Nat.le_trans (Nat.add_le_add hx hy) (Nat.le_of_eq (by lib_nat))
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hA)

theorem aMono {A x a b : Nat} (hA : 1 ≤ A) (hx : x ≤ A ^ a) (hab : a ≤ b) : x ≤ A ^ b :=
  Nat.le_trans hx (pw_le_r hA hab)

theorem aOne {A x : Nat} (hx : x ≤ A) : x ≤ A ^ 1 := Nat.le_trans hx (Nat.le_of_eq (Nat.one_mul A).symm)

theorem aAdd' {A x y a b : Nat} (hA : 2 ≤ A) (hx : x ≤ A ^ a) (hy : y ≤ A ^ b) : x + y ≤ A ^ (a + b + 1) :=
  aAdd hA (aMono (Nat.le_trans (Nat.le_succ 1) hA) hx (Nat.le_add_right a b))
    (aMono (Nat.le_trans (Nat.le_succ 1) hA) hy (Nat.le_add_left b a))

end LibAccClosedArith

#print axioms LibAccClosedArith.one_le_pow
#print axioms LibAccClosedArith.pw_le_r
#print axioms LibAccClosedArith.pow_mul'
#print axioms LibAccClosedArith.two_pow_lt
#print axioms LibAccClosedArith.depth_min
#print axioms LibAccClosedArith.depth_pos
#print axioms LibAccClosedArith.le_pow_depth
#print axioms LibAccClosedArith.pow_le_two
#print axioms LibAccClosedArith.pow_lt_depth
#print axioms LibAccClosedArith.sqNat_pow
#print axioms LibAccClosedArith.aMul
#print axioms LibAccClosedArith.aPow
#print axioms LibAccClosedArith.aAdd
#print axioms LibAccClosedArith.aMono
#print axioms LibAccClosedArith.aOne
#print axioms LibAccClosedArith.aAdd'
