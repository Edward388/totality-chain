/-
  lib/acc/AccTailParam.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, parameters): a
  concrete choice of the tail-count weights. With a = A, b = A + 1, B = 4A(A+1), m = 2A(A+1), h = j·m and e = i·A
  (J + e = h, K = h + e): if C·2^j < 2^i then C·(2A+1)^(2h) < 2^(2h)·((A+1)^K·A^J). The proof splits the powers
  into blocks and uses bern_half ((B+1)^m ≤ 2·B^m) and bern_two ((A+1)^A ≥ 2·A^A). With A ≈ M this realizes the
  condition hsmall of hard_exists / scan_hard at agreement threshold K/N = 1/2 + i·A/(2·j·m).
    pw_add, pw_mul, mul_pow', blocks_up, blocks_low, tail_param
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBernoulli

namespace LibAccTailParam
open LibAccBernoulli

theorem pw_pos (x : Nat) (hx : 0 < x) : ∀ n, 0 < x ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_le_mul (pw_pos x hx n) hx

theorem pw_add (x a : Nat) : ∀ b, x ^ (a + b) = x ^ a * x ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show x ^ (a + b) * x = x ^ a * (x ^ b * x)
    rw [pw_add x a b]; generalize x ^ a = P; generalize x ^ b = Q; lib_nat

theorem pw_mul (x a : Nat) : ∀ b, x ^ (a * b) = (x ^ a) ^ b
  | 0 => rfl
  | b + 1 => by
    show x ^ (a * b + a) = (x ^ a) ^ b * x ^ a
    rw [pw_add, pw_mul x a b]

theorem mul_pow' (x y : Nat) : ∀ n, (x * y) ^ n = x ^ n * y ^ n
  | 0 => rfl
  | n + 1 => by
    show (x * y) ^ n * (x * y) = x ^ n * x * (y ^ n * y)
    rw [mul_pow' x y n]; generalize x ^ n = P; generalize y ^ n = Q; lib_nat

theorem blocks_up (B m : Nat) (h1 : (B + 1) ^ m ≤ 2 * B ^ m) : ∀ j, (B + 1) ^ (m * j) ≤ 2 ^ j * B ^ (m * j)
  | 0 => Nat.le_refl 1
  | j + 1 => by
    show (B + 1) ^ (m * j + m) ≤ 2 ^ j * 2 * B ^ (m * j + m)
    rw [pw_add, pw_add]
    have e : 2 ^ j * 2 * (B ^ (m * j) * B ^ m) = (2 ^ j * B ^ (m * j)) * (2 * B ^ m) := by
      generalize 2 ^ j = P; generalize B ^ (m * j) = Q; generalize B ^ m = R; lib_nat
    rw [e]
    exact Nat.mul_le_mul (blocks_up B m h1 j) h1

theorem blocks_low (A : Nat) (h1 : 2 * A ^ A ≤ (A + 1) ^ A) : ∀ i, 2 ^ i * A ^ (A * i) ≤ (A + 1) ^ (A * i)
  | 0 => Nat.le_refl 1
  | i + 1 => by
    show 2 ^ i * 2 * A ^ (A * i + A) ≤ (A + 1) ^ (A * i + A)
    rw [pw_add, pw_add]
    have e : 2 ^ i * 2 * (A ^ (A * i) * A ^ A) = (2 ^ i * A ^ (A * i)) * (2 * A ^ A) := by
      generalize 2 ^ i = P; generalize A ^ (A * i) = Q; generalize A ^ A = R; lib_nat
    rw [e]
    exact Nat.mul_le_mul (blocks_low A h1 i) h1

/-- **A concrete choice of the tail-count weights.** -/
theorem tail_param (A j i C J : Nat) (hA : 1 ≤ A) (hJ : J + A * i = 2 * A * (A + 1) * j)
    (hC : C * 2 ^ j < 2 ^ i) :
    C * (2 * A + 1) ^ (2 * (2 * A * (A + 1) * j)) <
      2 ^ (2 * (2 * A * (A + 1) * j)) * ((A + 1) ^ (2 * A * (A + 1) * j + A * i) * A ^ J) := by
  -- notation
  have hm : 1 ≤ 2 * A * (A + 1) := by
    have : A ≤ 2 * A * (A + 1) := by
      have e : 2 * A * (A + 1) = A + (A * (2 * A + 1)) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
    exact Nat.le_trans hA this
  generalize hmdef : 2 * A * (A + 1) = m at hJ hm ⊢
  have hB : (4 * A * (A + 1) + 1) ^ m ≤ 2 * (4 * A * (A + 1)) ^ m := by
    have e : 4 * A * (A + 1) = 2 * m := by rw [← hmdef]; lib_nat
    rw [e]; exact bern_half m hm
  -- left side
  have hL : (2 * A + 1) ^ (2 * (m * j)) = (4 * A * (A + 1) + 1) ^ (m * j) := by
    rw [pw_mul]
    have e : (2 * A + 1) ^ 2 = 4 * A * (A + 1) + 1 := by show 1 * (2 * A + 1) * (2 * A + 1) = _ ; lib_nat
    rw [e]
  have hL2 : (4 * A * (A + 1) + 1) ^ (m * j) ≤ 2 ^ j * (4 * A * (A + 1)) ^ (m * j) := blocks_up _ m hB j
  -- right side times A^(A i)
  have hR : 2 ^ (2 * (m * j)) * ((A + 1) ^ (m * j + A * i) * A ^ J) * A ^ (A * i) =
      (4 * A * (A + 1)) ^ (m * j) * (A + 1) ^ (A * i) := by
    have e1 : (4 * A * (A + 1)) ^ (m * j) = (2 ^ 2) ^ (m * j) * A ^ (m * j) * (A + 1) ^ (m * j) := by
      rw [show 4 * A * (A + 1) = (2 ^ 2 * A) * (A + 1) by lib_nat, mul_pow', mul_pow']
    have e2 : 2 ^ (2 * (m * j)) = (2 ^ 2) ^ (m * j) := pw_mul 2 2 (m * j)
    have e3 : A ^ (m * j) = A ^ J * A ^ (A * i) := by rw [← pw_add, hJ]
    rw [e1, e2, e3, pw_add]
    generalize (2 ^ 2) ^ (m * j) = P; generalize (A + 1) ^ (m * j) = Q; generalize (A + 1) ^ (A * i) = R
    generalize A ^ J = S; generalize A ^ (A * i) = T
    lib_nat
  have hlow := blocks_low A (bern_two A hA) i
  have hApos : 0 < A ^ (A * i) := pw_pos _ hA _
  have key : C * (2 * A + 1) ^ (2 * (m * j)) * A ^ (A * i) <
      2 ^ (2 * (m * j)) * ((A + 1) ^ (m * j + A * i) * A ^ J) * A ^ (A * i) := by
    rw [hR, hL]
    have s1 : C * (4 * A * (A + 1) + 1) ^ (m * j) * A ^ (A * i) ≤ C * (2 ^ j * (4 * A * (A + 1)) ^ (m * j)) * A ^ (A * i) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL2)
    refine Nat.lt_of_le_of_lt s1 ?_
    have e4 : C * (2 ^ j * (4 * A * (A + 1)) ^ (m * j)) * A ^ (A * i) = (4 * A * (A + 1)) ^ (m * j) * ((C * 2 ^ j) * A ^ (A * i)) := by
      generalize 2 ^ j = P; generalize (4 * A * (A + 1)) ^ (m * j) = Q; generalize A ^ (A * i) = R; lib_nat
    rw [e4]
    have hBpos : 0 < (4 * A * (A + 1)) ^ (m * j) := pw_pos _ (Nat.lt_of_lt_of_le hA (by
      have e : 4 * A * (A + 1) = A + A * (4 * A + 3) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _)) _
    refine Nat.mul_lt_mul_of_pos_left ?_ hBpos
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC hApos) hlow
  cases Nat.decLt (C * (2 * A + 1) ^ (2 * (m * j))) (2 ^ (2 * (m * j)) * ((A + 1) ^ (m * j + A * i) * A ^ J)) with
  | isTrue hh => exact hh
  | isFalse hh => exact absurd key (Nat.not_lt_of_le (Nat.mul_le_mul_right _ (Nat.ge_of_not_lt hh)))

end LibAccTailParam

#print axioms LibAccTailParam.pw_pos
#print axioms LibAccTailParam.pw_add
#print axioms LibAccTailParam.pw_mul
#print axioms LibAccTailParam.mul_pow'
#print axioms LibAccTailParam.blocks_up
#print axioms LibAccTailParam.blocks_low
#print axioms LibAccTailParam.tail_param
