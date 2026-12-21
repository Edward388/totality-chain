/-
  lib/acc/AccBernoulli.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, parameters):
  integer Bernoulli bounds for choosing the parameters of the tail count. Lower: A·(A+1)^k ≥ A^k·(A+k), hence
  (A+1)^A ≥ 2·A^A. Upper: if m + s = B then (B+1)^m·s ≤ B^(m+1), hence (2m+1)^m ≤ 2·(2m)^m. These give
  (1+1/A)^A ≥ 2 and (1+1/(2m))^m ≤ 2 without division, which is what makes the weighted tail count
  (2A+1)^N ≤ 2^N·A^J·(A+1)^K·(small) checkable.
    bern_low, bern_two, bern_up, bern_half
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScanHard

namespace LibAccBernoulli

theorem bern_low (A : Nat) : ∀ k : Nat, A ^ k * (A + k) ≤ A * (A + 1) ^ k
  | 0 => by show 1 * (A + 0) ≤ A * 1; rw [Nat.one_mul, Nat.add_zero, Nat.mul_one]; exact Nat.le_refl A
  | k + 1 => by
    have ih := bern_low A k
    show A ^ k * A * (A + (k + 1)) ≤ A * ((A + 1) ^ k * (A + 1))
    have h2 : A ^ k * A * (A + (k + 1)) ≤ A ^ k * (A + k) * (A + 1) := by
      have e : A ^ k * (A + k) * (A + 1) = A ^ k * A * (A + (k + 1)) + A ^ k * k := by
        generalize A ^ k = P; lib_nat
      rw [e]; exact Nat.le_add_right _ _
    refine Nat.le_trans h2 ?_
    have e3 : A * ((A + 1) ^ k * (A + 1)) = A * (A + 1) ^ k * (A + 1) := by
      generalize (A + 1) ^ k = Q; lib_nat
    rw [e3]
    exact Nat.mul_le_mul_right _ ih

theorem bern_two (A : Nat) (hA : 1 ≤ A) : 2 * A ^ A ≤ (A + 1) ^ A := by
  have h := bern_low A A
  have e : A ^ A * (A + A) = A * (2 * A ^ A) := by generalize A ^ A = P; lib_nat
  rw [e] at h
  match A, hA with
  | A' + 1, _ => exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos A')

theorem bern_up (B : Nat) : ∀ (m s : Nat), m + s = B → (B + 1) ^ m * s ≤ B ^ (m + 1)
  | 0, s, h => by
    show 1 * s ≤ 1 * B
    rw [Nat.one_mul, Nat.one_mul]; exact Nat.le_of_eq ((Nat.zero_add s).symm.trans h)
  | m + 1, s, h => by
    have ih := bern_up B m (s + 1) (by rw [← h]; lib_nat)
    have hs : s ≤ B := by rw [← h]; exact Nat.le_add_left _ _
    show (B + 1) ^ m * (B + 1) * s ≤ B ^ (m + 1) * B
    have h1 : (B + 1) * s ≤ B * (s + 1) := by
      have e1 : (B + 1) * s = B * s + s := by lib_nat
      have e2 : B * (s + 1) = B * s + B := by lib_nat
      rw [e1, e2]; exact Nat.add_le_add_left hs _
    have e3 : (B + 1) ^ m * (B + 1) * s = (B + 1) ^ m * ((B + 1) * s) := by
      generalize (B + 1) ^ m = P; lib_nat
    rw [e3]
    refine Nat.le_trans (Nat.mul_le_mul_left _ h1) ?_
    have e4 : (B + 1) ^ m * (B * (s + 1)) = B * ((B + 1) ^ m * (s + 1)) := by
      generalize (B + 1) ^ m = P; lib_nat
    rw [e4, Nat.mul_comm (B ^ (m + 1)) B]
    exact Nat.mul_le_mul_left B ih

theorem bern_half (m : Nat) (hm : 1 ≤ m) : (2 * m + 1) ^ m ≤ 2 * (2 * m) ^ m := by
  have h := bern_up (2 * m) m m (by lib_nat)
  have e : (2 * m) ^ (m + 1) = m * (2 * (2 * m) ^ m) := by
    show (2 * m) ^ m * (2 * m) = _
    generalize (2 * m) ^ m = P; lib_nat
  rw [e, Nat.mul_comm] at h
  match m, hm with
  | m' + 1, _ => exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos m')

end LibAccBernoulli

#print axioms LibAccBernoulli.bern_low
#print axioms LibAccBernoulli.bern_two
#print axioms LibAccBernoulli.bern_up
#print axioms LibAccBernoulli.bern_half
