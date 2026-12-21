/-
  lib/acc/AccMWMA.lean — T46 shared library, P vs NP cell 4 (A3-EW): the size conditions of the Murray–Williams
  "almost almost-everywhere" Merlin–Arthur lower bound (STOC 2018, Theorem 3.1) for polynomial sizes. With s(n) = n^k,
  s₂(n) = n^(2·d₂·k) and s₁(n) = n^(2·d₂·k·k + (2·d₁+1)·k) the three conditions
    (i) s₂ ≥ s^(2d₂), (ii) s₁ ≥ s(s₂), (iii) s₁ ≥ s^(2d₁+1)
  hold for every n ≥ 1, and the protocol time s₁² · s₂^d₃ is n^E with E = 2·(2d₂k·k + (2d₁+1)k) + 2d₂k·d₃ = O(k²).
    pow_le_exp1     1 ≤ n, a ≤ b ⇒ n^a ≤ n^b
    ma_cond_i, ma_cond_ii, ma_cond_iii, ma_time
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMWThm11

namespace LibAccMWMA
open LibAccEwParam LibAccMWSize

theorem pow_le_exp1 {n : Nat} (hn : 1 ≤ n) : ∀ {a b : Nat}, a ≤ b → n ^ a ≤ n ^ b := by
  intro a b h
  match Nat.le.dest h with
  | ⟨c, hc⟩ =>
    rw [← hc, pow_add']
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (one_le_pow n hn c))

def sS (k n : Nat) : Nat := n ^ k
def s2S (k d2 n : Nat) : Nat := n ^ (2 * d2 * k)
def s1S (k d1 d2 n : Nat) : Nat := n ^ (2 * d2 * k * k + (2 * d1 + 1) * k)

theorem ma_cond_i (k d2 n : Nat) : sS k n ^ (2 * d2) ≤ s2S k d2 n := by
  show (n ^ k) ^ (2 * d2) ≤ n ^ (2 * d2 * k)
  rw [pow_mul']
  exact Nat.le_of_eq (congrArg (n ^ ·) (show k * (2 * d2) = 2 * d2 * k by lib_nat))

theorem ma_cond_ii (k d1 d2 n : Nat) (hn : 1 ≤ n) : sS k (s2S k d2 n) ≤ s1S k d1 d2 n := by
  show (n ^ (2 * d2 * k)) ^ k ≤ n ^ (2 * d2 * k * k + (2 * d1 + 1) * k)
  rw [pow_mul']
  exact pow_le_exp1 hn (Nat.le_add_right _ _)

theorem ma_cond_iii (k d1 d2 n : Nat) (hn : 1 ≤ n) : sS k n ^ (2 * d1 + 1) ≤ s1S k d1 d2 n := by
  show (n ^ k) ^ (2 * d1 + 1) ≤ n ^ (2 * d2 * k * k + (2 * d1 + 1) * k)
  rw [pow_mul']
  exact pow_le_exp1 hn (Nat.le_trans (Nat.le_of_eq (show k * (2 * d1 + 1) = (2 * d1 + 1) * k by lib_nat)) (Nat.le_add_left _ _))

/-- **The protocol time is n^(O(k^2)).** -/
theorem ma_time (k d1 d2 d3 n : Nat) :
    s1S k d1 d2 n ^ 2 * s2S k d2 n ^ d3 = n ^ (2 * (2 * d2 * k * k + (2 * d1 + 1) * k) + 2 * d2 * k * d3) := by
  show (n ^ (2 * d2 * k * k + (2 * d1 + 1) * k)) ^ 2 * (n ^ (2 * d2 * k)) ^ d3 = _
  rw [pow_mul', pow_mul', ← pow_add']
  exact congrArg (n ^ ·) (show (2 * d2 * k * k + (2 * d1 + 1) * k) * 2 + 2 * d2 * k * d3 = 2 * (2 * d2 * k * k + (2 * d1 + 1) * k) + 2 * d2 * k * d3 by lib_nat)

end LibAccMWMA

#print axioms LibAccMWMA.pow_le_exp1
#print axioms LibAccMWMA.ma_cond_i
#print axioms LibAccMWMA.ma_cond_ii
#print axioms LibAccMWMA.ma_cond_iii
#print axioms LibAccMWMA.ma_time
