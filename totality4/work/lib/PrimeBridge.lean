/-
  lib/PrimeBridge.lean — T46 shared library, cycle 219: bridges between four prime predicates.

    LibPrimePow.Prime q       1 < q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q
    LibZp.Prime1 k            ∀ d, d ∣ k + 1 → d = 1 ∨ d = k + 1     (p = k + 1)
    FTAChain.Pr p             (∃ j, p = j + 2) ∧ ∀ d, Dv d p → d = 1 ∨ d = p     (Dv d n := ∃ q, n = q d)
    LibPrimeTest.isPrimeB p   computation
  prime_of_Pr, Pr_of_prime, prime1_of_prime, prime_of_prime1 (k ≥ 1), prime_of_isPrimeB, Pr_of_isPrimeB, prime1_of_isPrimeB
  Lean 4 core only, no axioms.
-/
import lib.PhiFact
import lib.FTABridge
import lib.ZpField

namespace LibPrimeB
open LibPrimePow

theorem prime_of_Pr {p : Nat} (h : FTAChain.Pr p) : Prime p := by
  obtain ⟨⟨j, hj⟩, h2⟩ := h
  exact ⟨by rw [hj]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j)),
    fun d ⟨c, hc⟩ => h2 d ⟨c, by rw [hc]; lib_nat⟩⟩

theorem Pr_of_prime {p : Nat} (h : Prime p) : FTAChain.Pr p := by
  obtain ⟨j, hj⟩ := LibNatSub.le_ex h.1
  exact ⟨⟨j, by rw [hj]; lib_nat⟩, fun d ⟨c, hc⟩ => h.2 d ⟨c, by rw [hc]; lib_nat⟩⟩

theorem prime1_of_prime {k : Nat} (h : Prime (k + 1)) : LibZp.Prime1 k := h.2

theorem prime_of_prime1 {k : Nat} (hk : 1 ≤ k) (h : LibZp.Prime1 k) : Prime (k + 1) :=
  ⟨Nat.succ_le_succ hk, h⟩

theorem prime_of_isPrimeB {p : Nat} (h : LibPrimeTest.isPrimeB p = true) : Prime p := LibPhiFact.prime_of_isPrimeB h

theorem Pr_of_isPrimeB {p : Nat} (h : LibPrimeTest.isPrimeB p = true) : FTAChain.Pr p := Pr_of_prime (prime_of_isPrimeB h)

theorem prime1_of_isPrimeB {k : Nat} (h : LibPrimeTest.isPrimeB (k + 1) = true) : LibZp.Prime1 k :=
  prime1_of_prime (prime_of_isPrimeB h)

example : FTAChain.Pr 97 ∧ LibZp.Prime1 96 ∧ Prime 97 :=
  ⟨Pr_of_isPrimeB (by decide), prime1_of_isPrimeB (by decide), prime_of_isPrimeB (by decide)⟩

end LibPrimeB

#print axioms LibPrimeB.prime_of_Pr
#print axioms LibPrimeB.Pr_of_prime
#print axioms LibPrimeB.prime_of_prime1

#print axioms LibPrimeB.prime1_of_prime
#print axioms LibPrimeB.prime_of_isPrimeB
#print axioms LibPrimeB.Pr_of_isPrimeB
#print axioms LibPrimeB.prime1_of_isPrimeB
