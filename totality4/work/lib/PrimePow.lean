/-
  lib/PrimePow.lean — T46 shared library, cycle 83: prime factors and prime powers (first step toward cyclicity of 𝔽_p^×).

    Prime q                  1 < q, divisors are 1 and q
    dvd_dec                  d ∣ n ∨ ¬ d ∣ n    (decided by remainder; no classical logic)
    exists_prime_dvd         2 ≤ n ⇒ prime factor q ∣ n
    split_q                  n > 0 ⇒ n = q^e · n₀, q ∤ n₀
    cop_pow                  q prime, q ∤ m ⇒ q^e and m are coprime
    pp_witness               n > 0, n ∤ M ⇒ some prime power q^e ∣ n, q^e ∤ M
  (agent3 LANGLANDS_LOG "needs cyclicity of 𝔽_p^×" (twice), agent1 FinCyclo "primitive root g".
   Next cycle: the order of an element of maximal order is a multiple of every order → primitive root.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GcdFun
import lib.Order

namespace LibPrimePow
open LibMod

def Prime (q : Nat) : Prop := 1 < q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

theorem dvd_dec (d n : Nat) (hd : 0 < d) : d ∣ n ∨ ¬ d ∣ n := by
  cases h : Nat.beq (md d n) 0 with
  | true => exact Or.inl (dvd_of_md_zero (beq_true h))
  | false =>
    right; intro hdn
    have := md_zero_of_dvd hd hdn
    rw [this] at h; exact Bool.noConfusion h

theorem pos_of_dvd {d n : Nat} (hn : 0 < n) (h : d ∣ n) : 0 < d := by
  cases d with
  | zero => obtain ⟨c, hc⟩ := h; rw [hc, FTAChain.nzero_mul] at hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ d => exact Nat.succ_le_succ (Nat.zero_le d)

/-- Search for a divisor within range (constructive case split). -/
theorem search (n : Nat) : ∀ B, (∃ d, 2 ≤ d ∧ d < B ∧ d ∣ n) ∨ (∀ d, 2 ≤ d → d < B → ¬ d ∣ n)
  | 0 => Or.inr fun _ _ h => absurd h (Nat.not_lt_zero _)
  | B + 1 => by
    cases search n B with
    | inl h => obtain ⟨d, h1, h2, h3⟩ := h; exact Or.inl ⟨d, h1, Nat.lt_succ_of_lt h2, h3⟩
    | inr h =>
      cases Nat.lt_or_ge B 2 with
      | inl hB =>
        right; intro d hd hdB
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hdB) hB) hd) (Nat.lt_irrefl _)
      | inr hB =>
        cases dvd_dec B n (Nat.lt_of_lt_of_le (by decide) hB) with
        | inl hd => exact Or.inl ⟨B, hB, Nat.lt_succ_self B, hd⟩
        | inr hd =>
          right; intro d h2 hdB
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hdB) with
          | inl hl => exact h d h2 hl
          | inr he => rw [he]; exact hd

theorem le_of_dvd {d n : Nat} (hn : 0 < n) (h : d ∣ n) : d ≤ n := LibOrd.le_of_dvd' hn h

/-- **A prime factor exists.** -/
theorem exists_prime_dvd : ∀ N n, n ≤ N → 2 ≤ n → ∃ q, Prime q ∧ q ∣ n
  | 0, n, hN, h2 => absurd (Nat.le_trans h2 hN) (by decide)
  | N + 1, n, hN, h2 => by
    have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) h2
    cases search n n with
    | inl h =>
      obtain ⟨d, hd2, hdn, hdd⟩ := h
      obtain ⟨q, hq, hqd⟩ := exists_prime_dvd N d (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hdn hN)) hd2
      exact ⟨q, hq, LibGcd.dvd_trans' hqd hdd⟩
    | inr h =>
      refine ⟨n, ⟨h2, fun d hd => ?_⟩, LibGcd.dvd_refl' n⟩
      have hdn := le_of_dvd hn hd
      cases Nat.lt_or_ge d 2 with
      | inl hl =>
        cases d with
        | zero => exact absurd (pos_of_dvd hn hd) (Nat.lt_irrefl 0)
        | succ d =>
          cases d with
          | zero => exact Or.inl rfl
          | succ d => exact absurd hl (by intro h'; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d)))))
      | inr hg =>
        cases Nat.lt_or_eq_of_le hdn with
        | inl hl => exact absurd hd (h d hg hl)
        | inr he => exact Or.inr he

theorem pow_pos {q : Nat} (hq : 0 < q) : ∀ e, 0 < q ^ e
  | 0 => Nat.lt_succ_self 0
  | e + 1 => by show 0 < q ^ e * q; exact LibOrd.pos_mul (pow_pos hq e) hq

/-- **Splitting off the q-part.** -/
theorem split_q {q : Nat} (hq : Prime q) : ∀ N n, n ≤ N → 0 < n → ∃ e n0, n = q ^ e * n0 ∧ ¬ q ∣ n0
  | 0, n, hN, hn => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn => by
    have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
    cases dvd_dec q n hq0 with
    | inr h => exact ⟨0, n, by show n = 1 * n; lib_nat, h⟩
    | inl h =>
      obtain ⟨n1, hn1⟩ := h
      have hn1p : 0 < n1 := by
        cases n1 with
        | zero => rw [hn1] at hn; exact absurd hn (Nat.lt_irrefl 0)
        | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
      have hlt : n1 < n := by
        rw [hn1]
        have : n1 * 1 < n1 * q := Nat.mul_lt_mul_of_pos_left hq.1 hn1p
        rw [show q * n1 = n1 * q by lib_nat]; rw [show n1 * 1 = n1 by lib_nat] at this; exact this
      obtain ⟨e, n0, he, hn0⟩ := split_q hq N n1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hn1p
      refine ⟨e + 1, n0, ?_, hn0⟩
      rw [hn1, he]; show q * (q ^ e * n0) = q ^ e * q * n0; lib_nat

/-- **q ∤ m ⇒ q^e and m are coprime.** -/
theorem cop_pow {q m : Nat} (hq : Prime q) (hm : ¬ q ∣ m) : ∀ e, ∀ d, d ∣ q ^ e → d ∣ m → d = 1
  | 0, d, h1, _ => LibGcd.dvd_one' h1
  | e + 1, d, h1, h2 => by
    have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
    have hg := LibGcdF.gcd_dvd_right d q
    cases hq.2 _ hg with
    | inr hgq =>
      exfalso; apply hm
      have : q ∣ d := by rw [← hgq]; exact LibGcdF.gcd_dvd_left d q
      exact LibGcd.dvd_trans' this h2
    | inl hg1 =>
      have hc : ∀ x, x ∣ d → x ∣ q → x = 1 := fun x xd xq => by
        have := LibGcdF.dvd_gcd xd xq; rw [hg1] at this; exact LibGcd.dvd_one' this
      exact cop_pow hq hm e d (LibGcd.gauss hc (show d ∣ q ^ e * q from h1)) h2

/-- **Witness for n ∤ M: a prime power.** -/
theorem pp_witness (M : Nat) : ∀ N n, n ≤ N → 0 < n → ¬ n ∣ M →
    ∃ q e, Prime q ∧ q ^ e ∣ n ∧ ¬ q ^ e ∣ M
  | 0, n, hN, hn, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, hnM => by
    have h2 : 2 ≤ n := by
      cases n with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ n =>
        cases n with
        | zero => exact absurd ⟨M, by lib_nat⟩ hnM
        | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
    obtain ⟨q, hq, hqn⟩ := exists_prime_dvd n n (Nat.le_refl n) h2
    have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
    obtain ⟨e, n0, he, hn0⟩ := split_q hq n n (Nat.le_refl n) hn
    have hqe : 0 < q ^ e := pow_pos hq0 e
    cases dvd_dec (q ^ e) M hqe with
    | inr h => exact ⟨q, e, hq, ⟨n0, he⟩, h⟩
    | inl h =>
      -- n0 ∤ M, n0 < n
      have hn0M : ¬ n0 ∣ M := fun h' => hnM (by rw [he]; exact LibGcd.coprime_mul_dvd (cop_pow hq hn0 e) h h')
      have hn0p : 0 < n0 := by
        cases n0 with
        | zero => rw [he, show q ^ e * 0 = 0 by lib_nat] at hn; exact absurd hn (Nat.lt_irrefl 0)
        | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
      have he1 : 1 ≤ e := by
        cases e with
        | zero => exfalso; apply hn0; rw [show n0 = n by rw [he]; show n0 = 1 * n0; lib_nat]; exact hqn
        | succ e => exact Nat.succ_le_succ (Nat.zero_le e)
      have hlt : n0 < n := by
        rw [he]
        have hqe2 : 2 ≤ q ^ e := by
          cases e with
          | zero => exact absurd he1 (Nat.lt_irrefl 0)
          | succ e =>
            show 2 ≤ q ^ e * q
            exact Nat.le_trans hq.1 (by
              have := Nat.mul_le_mul_right q (pow_pos hq0 e)
              rw [show 1 * q = q by lib_nat] at this; exact this)
        have := Nat.mul_le_mul_right n0 hqe2
        exact Nat.lt_of_lt_of_le (by
          show n0 < 2 * n0
          have := Nat.add_lt_add_left hn0p n0
          rw [show n0 + 0 = n0 by lib_nat, show n0 + n0 = 2 * n0 by lib_nat] at this; exact this) this
      obtain ⟨q', e', hq', h1, h3⟩ := pp_witness M N n0 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hn0p hn0M
      exact ⟨q', e', hq', LibGcd.dvd_trans' h1 ⟨q ^ e, by rw [he]; lib_nat⟩, h3⟩

end LibPrimePow

#print axioms LibPrimePow.exists_prime_dvd
#print axioms LibPrimePow.split_q
#print axioms LibPrimePow.cop_pow
#print axioms LibPrimePow.pp_witness

#print axioms LibPrimePow.dvd_dec
#print axioms LibPrimePow.pos_of_dvd
#print axioms LibPrimePow.search
#print axioms LibPrimePow.le_of_dvd
#print axioms LibPrimePow.pow_pos
