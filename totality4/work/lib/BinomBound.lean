/-
  lib/BinomBound.lean — T46 shared library: upper and lower bounds for binomial coefficients over Nat
  (LibBinom.C, Pascal recursion), by hand without the core order lemmas that pull in propext.
    pow_mono_base   a ≤ b  ⇒  a^k ≤ b^k
    C_le_pow        C n k ≤ n^k
    C_le_two_pow    C n k ≤ 2^n
    C_mono          C n k ≤ C (n + 1) k
    C_pos           k ≤ n  ⇒  1 ≤ C n k
    dfact, dfact_le_pow   n (n − 1) ⋯ (n − k + 1) ≤ n^k
    band            C (k + d + 1) (d + 1) ≤ C k (d + 1) + (d + 1)(k + d + 1)^d   (agent2 hodge/BandCnt)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Binom

namespace LibBinomBound
open LibBinom

theorem le_tr {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Nat.le_trans h1 h2

theorem add_mono {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := Nat.add_le_add h1 h2

theorem mul_mono {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := Nat.mul_le_mul h1 h2

theorem pow_mono_base {a b : Nat} (h : a ≤ b) : ∀ k, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => mul_mono (pow_mono_base h k) h

/-- **C n k ≤ n^k.** -/
theorem C_le_pow : ∀ n k, C n k ≤ n ^ k
  | 0, 0 => Nat.le_refl 1
  | 0, _ + 1 => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl 1
  | n + 1, k + 1 => by
    show C n k + C n (k + 1) ≤ (n + 1) ^ k * (n + 1)
    have h1 : C n k ≤ (n + 1) ^ k := le_tr (C_le_pow n k) (pow_mono_base (Nat.le_succ n) k)
    have h2 : C n (k + 1) ≤ (n + 1) ^ k * n := le_tr (C_le_pow n (k + 1)) (mul_mono (pow_mono_base (Nat.le_succ n) k) (Nat.le_refl n))
    have e : (n + 1) ^ k * (n + 1) = (n + 1) ^ k + (n + 1) ^ k * n := by
      generalize (n + 1) ^ k = P; lib_nat
    rw [e]; exact add_mono h1 h2

theorem one_le_pow2 : ∀ n, 1 ≤ 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    have e : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by show 2 ^ n * 2 = _; generalize 2 ^ n = P; lib_nat
    rw [e]; exact le_tr (one_le_pow2 n) (Nat.le_add_right _ _)

/-- **C n k ≤ 2^n.** -/
theorem C_le_two_pow : ∀ n k, C n k ≤ 2 ^ n
  | 0, 0 => Nat.le_refl 1
  | 0, _ + 1 => Nat.zero_le _
  | n + 1, 0 => one_le_pow2 (n + 1)
  | n + 1, k + 1 => by
    show C n k + C n (k + 1) ≤ 2 ^ n * 2
    have e : 2 ^ n * 2 = 2 ^ n + 2 ^ n := by generalize 2 ^ n = P; lib_nat
    rw [e]; exact add_mono (C_le_two_pow n k) (C_le_two_pow n (k + 1))

/-- **Monotone in n.** -/
theorem C_mono : ∀ n k, C n k ≤ C (n + 1) k
  | _, 0 => by rw [C_zero_right, C_zero_right]; exact Nat.le_refl 1
  | n, k + 1 => by
    show C n (k + 1) ≤ C n k + C n (k + 1)
    exact Nat.le_add_left _ _

/-- **Positive below the top.** -/
theorem C_pos : ∀ n k, k ≤ n → 1 ≤ C n k
  | n, 0, _ => by rw [C_zero_right]; exact Nat.le_refl 1
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k + 1, h => by
    show 1 ≤ C n k + C n (k + 1)
    exact le_tr (C_pos n k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

/-- falling factorial n (n − 1) ⋯ (n − k + 1). -/
def dfact (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => dfact n k * (n - k)

/-- **Falling factorials are at most n^k.** -/
theorem dfact_le_pow (n : Nat) : ∀ k, dfact n k ≤ n ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => mul_mono (dfact_le_pow n k) (Nat.sub_le n k)

/-- **The band bound.** -/
theorem band (k d : Nat) : C (k + d + 1) (d + 1) ≤ C k (d + 1) + (d + 1) * (k + d + 1) ^ d := by
  have step : ∀ j, C (k + j) (d + 1) ≤ C k (d + 1) + j * (k + j) ^ d := by
    intro j
    induction j with
    | zero => exact Nat.le_add_right _ _
    | succ j ih =>
      show C (k + j) d + C (k + j) (d + 1) ≤ C k (d + 1) + (j + 1) * (k + j + 1) ^ d
      have h1 : C (k + j) d ≤ (k + j + 1) ^ d := le_tr (C_le_pow _ _) (pow_mono_base (Nat.le_succ _) d)
      have h2 : C (k + j) (d + 1) ≤ C k (d + 1) + j * (k + j + 1) ^ d :=
        le_tr ih (add_mono (Nat.le_refl _) (mul_mono (Nat.le_refl j) (pow_mono_base (Nat.le_succ _) d)))
      have e : C k (d + 1) + (j + 1) * (k + j + 1) ^ d = (k + j + 1) ^ d + (C k (d + 1) + j * (k + j + 1) ^ d) := by
        generalize (k + j + 1) ^ d = P; generalize C k (d + 1) = c; lib_nat
      rw [e]; exact add_mono h1 h2
  have := step (d + 1)
  rw [show k + (d + 1) = k + d + 1 by lib_nat] at this
  exact this

end LibBinomBound

#print axioms LibBinomBound.le_tr
#print axioms LibBinomBound.add_mono
#print axioms LibBinomBound.mul_mono
#print axioms LibBinomBound.pow_mono_base
#print axioms LibBinomBound.C_le_pow
#print axioms LibBinomBound.one_le_pow2
#print axioms LibBinomBound.C_le_two_pow
#print axioms LibBinomBound.C_mono
#print axioms LibBinomBound.C_pos
#print axioms LibBinomBound.dfact_le_pow
#print axioms LibBinomBound.band
