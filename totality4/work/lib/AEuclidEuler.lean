/-
  lib/AEuclidEuler.lean — T46 shared library (for agent1/agent2 (Euclid–Euler classification)):
    even_perfect_form   n even, 0 < n, σ(n) = 2n  ⇒  ∃ a q, q prime ∧ q + 1 = 2^(a+2) ∧ n = 2^(a+1) q
    euclid_euler_iff    for even n > 0:  σ(n) = 2n  ↔  ∃ a q, q prime ∧ q + 1 = 2^(a+2) ∧ n = 2^(a+1) q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AEulerPerfect

namespace LibAEuclidEuler
open DetChain LibInt

theorem even_perfect_form {n : Nat} (hn : 0 < n) (he : 2 ∣ n)
    (hp : LibDivFun.sig intR 1 n = 2 * (n : Int)) :
    ∃ a q, LibPrimePow.Prime q ∧ q + 1 = 2 ^ (a + 2) ∧ n = 2 ^ (a + 1) * q := by
  obtain ⟨e, m, hnm, hodd⟩ := LibPrimePow.split_q LibMultUnique.prime2 n n (Nat.le_refl n) hn
  have hm0 : 0 < m := by
    cases m with
    | zero => rw [Nat.mul_zero] at hnm; rw [hnm] at hn; exact absurd hn (Nat.lt_irrefl 0)
    | succ k => exact Nat.zero_lt_succ k
  cases e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at hnm
    exact absurd (hnm ▸ he) hodd
  | succ a =>
    rw [hnm] at hp
    obtain ⟨hq, hq1⟩ := LibAEulerPerfect.euler_even_perfect a m hm0 hodd hp
    exact ⟨a, m, hq, hq1, hnm⟩

theorem euclid_euler_iff {n : Nat} (hn : 0 < n) (he : 2 ∣ n) :
    LibDivFun.sig intR 1 n = 2 * (n : Int) ↔
      ∃ a q, LibPrimePow.Prime q ∧ q + 1 = 2 ^ (a + 2) ∧ n = 2 ^ (a + 1) * q :=
  ⟨even_perfect_form hn he, fun ⟨_, _, hq, hq1, hnq⟩ => by rw [hnq]; exact LibAPerfect.euclid_perfect hq hq1⟩

end LibAEuclidEuler

#print axioms LibAEuclidEuler.even_perfect_form
#print axioms LibAEuclidEuler.euclid_euler_iff
