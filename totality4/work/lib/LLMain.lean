/-
  lib/LLMain.lean — T46 shared library, cycle 675 (G513, G514): sufficiency direction of the Lucas–Lehmer test.

    small_factor  M = de, d ∉ {1, M} ⇒ ∃ q prime, q ∣ M, q² ≤ M
    ll_prime      M' + 2 = 2^{n+2} (M = M' + 1 = 2^{n+2} − 1), s_n = 0 in ℤ/M ⇒ the only divisors of M are 1, M
  Lean 4 core only, no axioms.
-/
import lib.LLMod
import lib.FFInst
import lib.Jacobsthal
import lib.PrimePow
import lib.SU2CGSupp

namespace LibLLMain
open DetChain LibRing LibMod LibLucasLehmer LibLucasEuler LibEulerCrit

/-- d ∣ n (own witness) and d ≤ n. -/
theorem le_of_wit {d n c : Nat} (h : n = d * c) (hn : 0 < n) : d ≤ n := by
  cases c with
  | zero => rw [h] at hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ c => rw [h]; show d ≤ d * c + d; exact Nat.le_add_left _ _

/-- **Small prime factor.** -/
theorem small_factor (Mn d e : Nat) (he : Mn = d * e) (hd1 : d ≠ 1) (hdM : d ≠ Mn) (hpos : 0 < Mn) :
    ∃ q f, LibPrimePow.Prime q ∧ Mn = q * f ∧ q * q ≤ Mn := by
  have hd0 : d ≠ 0 := fun h => by rw [h, Nat.zero_mul] at he; rw [he] at hpos; exact Nat.lt_irrefl 0 hpos
  have he0 : e ≠ 0 := fun h => by rw [h, Nat.mul_zero] at he; rw [he] at hpos; exact Nat.lt_irrefl 0 hpos
  have he1 : e ≠ 1 := fun h => by rw [h, Nat.mul_one] at he; exact hdM he.symm
  have two_le : ∀ x, x ≠ 0 → x ≠ 1 → 2 ≤ x := fun x h0 h1 => by
    cases x with
    | zero => exact absurd rfl h0
    | succ x => cases x with
      | zero => exact absurd rfl h1
      | succ x => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le x))
  -- r = min(d, e)
  have hr : ∃ r c, 2 ≤ r ∧ Mn = r * c ∧ r * r ≤ Mn := by
    cases Nat.lt_or_ge d e with
    | inl h => exact ⟨d, e, two_le d hd0 hd1, he, by rw [he]; exact Nat.mul_le_mul_left d (Nat.le_of_lt h)⟩
    | inr h => exact ⟨e, d, two_le e he0 he1, by rw [he, Nat.mul_comm], by rw [he]; exact Nat.mul_le_mul h (Nat.le_refl e)⟩
  obtain ⟨r, c, h2r, hrc, hrr⟩ := hr
  obtain ⟨q, hq, f, hf⟩ := LibPrimePow.exists_prime_dvd r r (Nat.le_refl r) h2r
  have hqr : q ≤ r := le_of_wit hf (Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2r)
  exact ⟨q, f * c, hq, by rw [hrc, hf]; lib_nat, Nat.le_trans (Nat.mul_le_mul hqr hqr) hrr⟩

/-- **Lucas–Lehmer (sufficiency direction).** -/
theorem ll_prime (n M' : Nat) (hM : M' + 2 = 2 ^ (n + 2))
    (h0 : ll (znR M') (four (znR M')) n = (znR M').zero) : ∀ d, d ∣ M' + 1 → d = 1 ∨ d = M' + 1 := by
  intro d ⟨e, he⟩
  cases Nat.decEq d 1 with
  | isTrue h => exact Or.inl h
  | isFalse hd1 =>
  cases Nat.decEq d (M' + 1) with
  | isTrue h => exact Or.inr h
  | isFalse hdM =>
  exfalso
  obtain ⟨q, f, ⟨hq1, _⟩, hqf, hqq⟩ := small_factor (M' + 1) d e he hd1 hdM (Nat.succ_pos M')
  -- q is odd, 2m + 3
  obtain ⟨a, ha | ha⟩ := LibPow2Ord.parity q
  · -- if even, contradicts M + 1 = 2^{n+2}
    apply LibSU2CGSupp.odd_ne_even (a * f) (2 ^ (n + 1))
    show a * f + a * f + 1 = 2 ^ (n + 1) + 2 ^ (n + 1)
    have : a * f + a * f + 1 = M' + 2 := by
      show a * f + a * f + 1 = (M' + 1) + 1
      rw [hqf, ha]; lib_nat
    rw [this, hM, Nat.pow_succ, Nat.mul_two]
  · cases a with
    | zero => rw [ha] at hq1; exact Nat.lt_irrefl 1 hq1
    | succ m =>
      have hqk : q = k m + 1 := by rw [ha]; show m + 1 + (m + 1) + 1 = 2 * (m + 1) + 1; rw [Nat.two_mul]
      subst hqk
      have hred := LibLLMod.ll_red M' (k m) ⟨f, hqf⟩ n h0
      haveI : DecidableEq (ZN (k m)) := decZN (k m)
      have h2 : (znR (k m)).add (znR (k m)).one (znR (k m)).one ≠ (znR (k m)).zero := by
        intro e2
        have v := congrArg Subtype.val e2
        have hq3 : 2 < k m + 1 := Nat.succ_lt_succ (show 1 < 2 * (m + 1) from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le m))))
        have h1lt : 1 < k m + 1 := Nat.lt_trans (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hq3
        change md (k m + 1) (md (k m + 1) 1 + md (k m + 1) 1) = md (k m + 1) 0 at v
        rw [md_of_lt (pos (k m)) h1lt, md_of_lt (pos (k m)) hq3, md_of_lt (pos (k m)) (pos (k m))] at v
        exact Nat.noConfusion v
      have hb := LibLLBound.ll_bound (znR (k m)) h2 (LibLegSum.allZN m) (LibFFInst.mem_allZN m) n hred
      rw [LibJac.len_allZN] at hb
      have := Nat.le_trans hb hqq
      rw [← hM] at this
      exact Nat.not_succ_le_self _ this

end LibLLMain

#print axioms LibLLMain.small_factor
#print axioms LibLLMain.ll_prime

#print axioms LibLLMain.le_of_wit
