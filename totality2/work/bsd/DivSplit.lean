/-
  bsd/DivSplit.lean — T39 (goal G289e-2): divisors of p·M for a prime p,
    dvd_prime_mul   n ∣ p·M ⇒ n ∣ M, or n = p·n′ with n′ ∣ M,
  applied repeatedly it lists the divisors of an explicit product of primes (the 24 divisors of c·Res = 2·3·97·73²
  in the second descent on the coverings of E_42486).
  Lean 4 core plus lib/Gcd, lib/Burnside (nat_cancel), lib/Semi (lib_nat).
-/
import lib.Gcd
import lib.Burnside
import lib.Semi

namespace DivSplit
open LibGcd LibBurnside

/-- **n ∣ p·M ⇒ n ∣ M or n = p·n′, n′ ∣ M** -/
theorem dvd_prime_mul {p n M : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp0 : 0 < p) (h : n ∣ p * M) :
    n ∣ M ∨ ∃ n', n = p * n' ∧ n' ∣ M := by
  obtain ⟨g, hgn, hgp, hgmax, _⟩ := bezout n p
  cases hp g hgp with
  | inl g1 =>
    left
    have hc : ∀ d, d ∣ n → d ∣ p → d = 1 := fun d hdn hdp => by
      have := hgmax d hdn hdp
      rw [g1] at this
      exact dvd_one' this
    exact gauss hc (show n ∣ M * p by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [← hk]; lib_nat⟩)
  | inr gp =>
    right
    rw [gp] at hgn
    obtain ⟨n', hn'⟩ := hgn
    refine ⟨n', hn', ?_⟩
    obtain ⟨k, hk⟩ := h
    have e : M * p = (n' * k) * p := by
      rw [show M * p = p * M by lib_nat, hk, hn']; lib_nat
    exact ⟨k, nat_cancel hp0 M (n' * k) e⟩

end DivSplit

#print axioms DivSplit.dvd_prime_mul
