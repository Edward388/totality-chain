/-
  lib/InfTemplate.lean — T46 shared library, cycle 222: template for "there are infinitely many primes ≡ r (mod m)".

    big_factor       q prime, q ∣ N, N = B!·t + 1 or N + 1 = B!·t ⇒ B < q
    inf_template     if for every B there is N_B > 0 with (i) N_B mod m ≠ 1, (ii) N_B ≡ ±1 (mod B!), (iii) prime factors of N_B are 1 or r mod m
                     ⇒ ∀ B, ∃ prime q > B, q mod m = r
  (Common skeleton of agent1 lang/Inf4mod5, Inf*mod8, Inf*mod12; what remains is (iii) — quadratic characters.)
  Lean 4 core only, no axioms.
-/
import lib.BadFactor
import lib.WilsonConv

namespace LibInfT
open LibMod LibPrimePow LibBadFactor LibWilsonC

theorem big_factor {q N B t : Nat} (hq : Prime q) (hd : q ∣ N)
    (hN : N = fact B * t + 1 ∨ N + 1 = fact B * t) : B < q := by
  cases Nat.lt_or_ge B q with
  | inl h => exact h
  | inr h =>
    exfalso
    have hf : q ∣ fact B * t :=
      LibGcd.dvd_mul_right' (dvd_fact (Nat.le_of_lt hq.1) B h) t
    have h1 : q ∣ 1 := by
      cases hN with
      | inl e => rw [e] at hd; exact LibPhiMul.dvd_cancel_add hd hf
      | inr e => rw [← e] at hf; exact LibPhiMul.dvd_cancel_add hf hd
    have := LibGcd.dvd_one' h1
    rw [this] at hq; exact Nat.lt_irrefl 1 hq.1

/-- **Infinitude template.** -/
theorem inf_template {m r : Nat} (hm : 2 ≤ m) (N : Nat → Nat) (hpos : ∀ B, 0 < N B)
    (hne : ∀ B, md m (N B) ≠ 1)
    (hfac : ∀ B, ∃ t, N B = fact B * t + 1 ∨ N B + 1 = fact B * t)
    (hall : ∀ B q, Prime q → q ∣ N B → md m q = 1 ∨ md m q = r) :
    ∀ B, ∃ q, Prime q ∧ B < q ∧ md m q = r := fun B => by
  obtain ⟨q, hq, hd, hr⟩ := two_class hm (hpos B) (hne B) (hall B)
  obtain ⟨t, ht⟩ := hfac B
  exact ⟨q, hq, big_factor hq hd ht, hr⟩

end LibInfT

#print axioms LibInfT.big_factor
#print axioms LibInfT.inf_template
