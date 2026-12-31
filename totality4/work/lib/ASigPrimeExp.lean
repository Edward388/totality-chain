/-
  lib/ASigPrimeExp.lean — T46 shared library (prime factors of σ(p^(ℓ−1)) for a prime ℓ):
    fermat_md        q = k + 1 prime, q ∤ a  ⇒  a^k ≡ 1 (mod q)            (LibFermat.fermat_unit)
    least_one        a^N ≡ 1 (mod q), N > 0  ⇒  a least r ∈ (0, N] with a^r ≡ 1, smaller ones fail (upward search)
    prime_factor_sig ℓ prime, (p − 1)·S + 1 = p^ℓ (S = σ(p^(ℓ−1))), q = k + 1 prime, q ∣ S
                     ⇒  q = ℓ  or  ℓ ∣ q − 1   (every prime factor of σ(p^(ℓ−1)) other than ℓ is ≡ 1 mod ℓ)
    example          σ(3^4) = 121: 11 ≡ 1 (mod 5)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigDvdOrd
import lib.FermatTest

namespace LibASigPrimeExp
open LibMod LibAPowCycle LibASigDvdOrd

/-- **Fermat, Nat form.** -/
theorem fermat_md {k a : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (ha : md (k + 1) a ≠ 0) : md (k + 1) (a ^ k) = 1 := by
  have hx : mk k a ≠ (znR k).zero := fun e => ha (congrArg Subtype.val e)
  have h := LibPrattC.of_pw hk (LibFermat.fermat_unit k hq (mk k a) hx)
  rw [LibFPM.pm_spec (Nat.succ_pos k)] at h
  exact h

/-- Upward search: either a least r ∈ (0, N] with f r, or f fails on all of (0, N]. -/
theorem search (f : Nat → Prop) (dec : ∀ r, f r ∨ ¬ f r) : ∀ N,
    (∃ r, 0 < r ∧ r ≤ N ∧ f r ∧ ∀ s, 0 < s → s < r → ¬ f s) ∨ (∀ s, 0 < s → s ≤ N → ¬ f s)
  | 0 => Or.inr (fun s hs hsN => absurd (Nat.lt_of_lt_of_le hs hsN) (Nat.lt_irrefl 0))
  | N + 1 => by
    cases search f dec N with
    | inl h =>
      obtain ⟨r, h0, hr, hf, hm⟩ := h
      exact Or.inl ⟨r, h0, Nat.le_succ_of_le hr, hf, hm⟩
    | inr h =>
      cases dec (N + 1) with
      | inl hf => exact Or.inl ⟨N + 1, Nat.succ_pos N, Nat.le_refl _, hf, fun s hs hsr => h s hs (Nat.le_of_lt_succ hsr)⟩
      | inr hn => exact Or.inr (fun s hs hsN => by
          cases Nat.eq_or_lt_of_le hsN with
          | inl e => rw [e]; exact hn
          | inr l => exact h s hs (Nat.le_of_lt_succ l))

theorem least_one {q a N : Nat} (hN : 0 < N) (h : md q (a ^ N) = 1) :
    ∃ r, 0 < r ∧ r ≤ N ∧ md q (a ^ r) = 1 ∧ ∀ s, s < r → 0 < s → md q (a ^ s) ≠ 1 := by
  have dec : ∀ r, md q (a ^ r) = 1 ∨ ¬ md q (a ^ r) = 1 := fun r =>
    match Nat.decEq (md q (a ^ r)) 1 with
    | isTrue e => Or.inl e
    | isFalse e => Or.inr e
  cases search (fun r => md q (a ^ r) = 1) dec N with
  | inl h' =>
    obtain ⟨r, h0, hr, hf, hm⟩ := h'
    exact ⟨r, h0, hr, hf, fun s hs h0s => hm s h0s hs⟩
  | inr h' => exact absurd h (h' N hN (Nat.le_refl N))

theorem md_zero_pow {q a : Nat} (q0 : 0 < q) (h : md q a = 0) (e : Nat) : md q (a ^ (e + 1)) = 0 := by
  have ⟨c, hc⟩ := dvd_of_md_zero h
  exact md_zero_of_dvd q0 ⟨a ^ e * c, by show a ^ e * a = q * (a ^ e * c); rw [hc]; lib_nat⟩

theorem pow1 (a : Nat) : a ^ 1 = a := by show 1 * a = a; lib_nat

/-- **Prime factors of σ(p^(ℓ−1)), ℓ prime: q = ℓ or q ≡ 1 (mod ℓ).** -/
theorem prime_factor_sig {e k P S : Nat} (hl : ∀ d, d ∣ e + 1 → d = 1 ∨ d = e + 1) (hk : 1 ≤ k)
    (hq : LibZp.Prime1 k) (hP0 : 0 < P) (hc : P * S + 1 = (P + 1) ^ (e + 1)) (h : k + 1 ∣ S) :
    k + 1 = e + 1 ∨ e + 1 ∣ k := by
  have h1q : 1 < k + 1 := Nat.succ_lt_succ hk
  have q0 : 0 < k + 1 := Nat.succ_pos k
  cases LibPrimePow.dvd_dec (k + 1) P q0 with
  | inl hqP =>
    cases hl (k + 1) (dvd_e_of_dvd_sig h1q hP0 hqP hc h) with
    | inl e1 =>
      have k0 : k = 0 := Nat.succ.inj e1
      rw [k0] at hk; exact absurd hk (by decide)
    | inr e2 => exact Or.inl e2
  | inr hnP =>
    have hv : md (k + 1) ((P + 1) ^ (e + 1)) = 1 := pow_of_dvd_sig h1q hc h
    have ha : md (k + 1) (P + 1) ≠ 0 := fun z => by
      rw [md_zero_pow q0 z e] at hv; exact Nat.noConfusion hv
    have hF := fermat_md hk hq ha
    obtain ⟨r, hr0, hrl, hr1, hmin⟩ := least_one (Nat.succ_pos e) hv
    have hrd : r ∣ e + 1 := no_small_one h1q hr0 hr1 hmin (e + 1) hv
    cases hl r hrd with
    | inl e1 =>
      rw [e1, pow1] at hr1
      exact (hnP (dvd_of_md hr1)).elim
    | inr e2 =>
      rw [e2] at hr1 hmin
      exact Or.inr (no_small_one h1q (Nat.succ_pos e) hr1 hmin k hF)

/-- Example: σ(3^4) = 121 = 11², and 11 ≡ 1 (mod 5). -/
theorem ex121 : (4 + 1 : Nat) ∣ 10 := by
  have h11 : LibZp.Prime1 10 := LibPrimeB.prime_of_isPrimeB (by decide : LibPrimeTest.isPrimeB 11 = true) |>.2
  have h5 : ∀ d, d ∣ 4 + 1 → d = 1 ∨ d = 4 + 1 := (LibPrimeB.prime_of_isPrimeB (by decide : LibPrimeTest.isPrimeB 5 = true)).2
  cases prime_factor_sig (e := 4) (P := 2) (S := 121) h5 (by decide) h11 (by decide) (by decide) ⟨11, rfl⟩ with
  | inl e => exact absurd e (by decide)
  | inr d => exact d

end LibASigPrimeExp

#print axioms LibASigPrimeExp.fermat_md
#print axioms LibASigPrimeExp.search
#print axioms LibASigPrimeExp.least_one
#print axioms LibASigPrimeExp.md_zero_pow
#print axioms LibASigPrimeExp.prime_factor_sig
#print axioms LibASigPrimeExp.ex121

#print axioms LibASigPrimeExp.pow1
