/-
  lib/IntZeroAllP.lean — T46 shared library (G1640): an integer divisible by every odd prime p ≠ ℓ is 0.

    fact_pos      1 ≤ B!
    big_prime     ∀ B, ∃ prime q > B   (a prime factor of B! + 1)
    odd_form      prime q > 2 ⇒ q = k m + 1 = 2m + 3 with LibZp.Prime1 (k m)
    small_mul     x = q·p, |x| < p ⇒ x = 0
    zero_of_all   (∀ odd primes p = k m + 1 ≠ ℓ, p ∣ x) ⇒ x = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.InfTemplate
import lib.EulerCrit
import lib.DivRem
import lib.IntRing

namespace LibIntZeroAllP
open LibPrimePow LibWilsonC

theorem fact_pos : ∀ B, 1 ≤ fact B
  | 0 => Nat.le_refl 1
  | B + 1 => Nat.mul_le_mul (fact_pos B) (Nat.succ_le_succ (Nat.zero_le B))

/-- **There are arbitrarily large primes.** -/
theorem big_prime (B : Nat) : ∃ q, Prime q ∧ B < q := by
  obtain ⟨q, hq, hd⟩ := exists_prime_dvd (fact B + 1) (fact B + 1) (Nat.le_refl _) (Nat.succ_le_succ (fact_pos B))
  exact ⟨q, hq, LibInfT.big_factor hq hd (Or.inl (by rw [Nat.mul_one]))⟩

/-- **An odd prime has the form k m + 1.** -/
theorem odd_form (q : Nat) (hq : Prime q) (h2 : 2 < q) : ∃ m, q = LibEulerCrit.k m + 1 ∧ LibZp.Prime1 (LibEulerCrit.k m) := by
  obtain ⟨a, r, hqa, hr⟩ := LibDivRem.rem_exists (m := 2) (by decide) q
  match r, hr with
  | 0, _ =>
    exfalso
    have hd : 2 ∣ q := ⟨a, by rw [hqa, Nat.add_zero, Nat.mul_comm]⟩
    cases hq.2 2 hd with
    | inl e => exact absurd e (by decide)
    | inr e => rw [← e] at h2; exact Nat.lt_irrefl 2 h2
  | 1, _ =>
    match a, hqa with
    | 0, e => rw [e] at h2; exact absurd h2 (by decide)
    | m + 1, e =>
      have e' : q = LibEulerCrit.k m + 1 := by rw [e, Nat.mul_comm]
      refine ⟨m, e', fun d hd => ?_⟩
      rw [← e'] at hd ⊢
      exact hq.2 d hd
  | r + 2, hr => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 2 r))

/-- **x = q·p with |x| < p ⇒ x = 0.** -/
theorem small_mul (p' : Nat) : ∀ (x q : Int), x.natAbs < p' + 1 → x = LibInt.intR.mul q (Int.ofNat (p' + 1)) → x = 0
  | .ofNat a, .ofNat b, hx, h => by
    have e : a = b * (p' + 1) := Int.ofNat.inj h
    cases b with
    | zero => rw [e, Nat.zero_mul]; rfl
    | succ c =>
      exfalso
      have h1 : p' + 1 ≤ a := by rw [e, Nat.succ_mul]; exact Nat.le_add_left _ _
      exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le hx h1)
  | .ofNat a, .negSucc c, _, h => by
    have h' : Int.ofNat a = Int.negSucc ((c + 1) * p' + c) := h
    exact Int.noConfusion h'
  | .negSucc a, .ofNat b, _, h => by
    have h' : Int.negSucc a = Int.ofNat (b * (p' + 1)) := h
    exact Int.noConfusion h'
  | .negSucc a, .negSucc c, hx, h => by
    exfalso
    have h' : Int.negSucc a = Int.negSucc ((c + 1) * p' + c) := h
    have e : a = (c + 1) * p' + c := Int.negSucc.inj h'
    have hx' : a + 1 < p' + 1 := hx
    have h1 : p' ≤ a := by
      rw [e]; exact Nat.le_trans (Nat.le_mul_of_pos_left p' (Nat.succ_pos c)) (Nat.le_add_right _ c)
    exact Nat.lt_irrefl (a + 1) (Nat.lt_of_lt_of_le hx' (Nat.succ_le_succ h1))

/-- **An integer divisible by every odd prime p ≠ ℓ is 0.** -/
theorem zero_of_all (x : Int) (ℓ : Nat)
    (h : ∀ m, LibZp.Prime1 (LibEulerCrit.k m) → LibEulerCrit.k m + 1 ≠ ℓ →
      ∃ q : Int, x = LibInt.intR.mul q (Int.ofNat (LibEulerCrit.k m + 1))) : x = 0 := by
  obtain ⟨p, hp, hB⟩ := big_prime (x.natAbs + ℓ + 2)
  have h2 : 2 < p := Nat.lt_of_le_of_lt (Nat.le_add_left 2 _) hB
  have hl : ℓ < p := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left ℓ x.natAbs) (Nat.le_add_right _ 2)) hB
  have hx : x.natAbs < p := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ ℓ) (Nat.le_add_right _ 2)) hB
  obtain ⟨m, hm, hpm⟩ := odd_form p hp h2
  obtain ⟨q, hq⟩ := h m hpm (fun e => by have h3 := hl; rw [hm, e] at h3; exact Nat.lt_irrefl ℓ h3)
  rw [hm] at hx
  exact small_mul (LibEulerCrit.k m) x q hx hq

end LibIntZeroAllP

#print axioms LibIntZeroAllP.fact_pos
#print axioms LibIntZeroAllP.big_prime
#print axioms LibIntZeroAllP.odd_form
#print axioms LibIntZeroAllP.small_mul
#print axioms LibIntZeroAllP.zero_of_all
