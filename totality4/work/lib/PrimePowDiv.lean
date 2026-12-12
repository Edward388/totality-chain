/-
  lib/PrimePowDiv.lean — T46 shared library: divisors of a prime power prime to the prime, in the form used by the
  Hecke recursion (lib/HeckePPr): every divisor of (q + 2)^k not divisible by q + 2 is 1.
    pow_succ_dvd     p ∣ p^(j+1)
    dvd_pow_cop      p prime, d ∣ p^k, p ∤ d ⇒ d = 1
    hpp_pow          the hypothesis hpp of LibHeckePPr.count_z / hecke_pp for N' + 1 = (q + 2)^k
    prime_of         the divisor form of primality used there, from LibPrimePow.Prime
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MobiusPow

namespace LibPrimePowDiv
open LibPrimePow

theorem pow_succ_dvd (p j : Nat) : p ∣ p ^ (j + 1) := ⟨p ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem dvd_pow_cop {p : Nat} (hp : Prime p) (k d : Nat) (hd : d ∣ p ^ k) (hn : ¬ p ∣ d) : d = 1 := by
  obtain ⟨j, _, hj⟩ := LibMobiusPow.dvd_prime_pow hp k d hd
  cases j with
  | zero => exact hj
  | succ i => exact absurd (hj ▸ pow_succ_dvd p i) hn

theorem hpp_pow {q : Nat} (hp : Prime (q + 2)) (k N' : Nat) (hk : (q + 2) ^ k = N' + 1) :
    ∀ d, d ∣ N' + 1 → ¬ (q + 2) ∣ d → d = 1 :=
  fun d hd hn => dvd_pow_cop hp k d (hk ▸ hd) hn

theorem prime_of {q : Nat} (hp : Prime (q + 2)) : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2 := hp.2

end LibPrimePowDiv

#print axioms LibPrimePowDiv.pow_succ_dvd
#print axioms LibPrimePowDiv.dvd_pow_cop
#print axioms LibPrimePowDiv.hpp_pow
#print axioms LibPrimePowDiv.prime_of
