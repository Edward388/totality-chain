/-
  lib/BinomAlt.lean — T46 shared library, cycle 226: C(p − 1, j) ≡ (−1)^j (mod p).

  p = k + 1 prime (LibZp.Prime1 k, 1 ≤ k):
    next_of_one      md p (a + b) = 0, md p a = 1 ⇒ md p b = k
    next_of_neg      md p (a + b) = 0, md p a = k ⇒ md p b = 1
    binom_alt        2i ≤ k ⇒ C(k, 2i) ≡ 1,  2i + 1 ≤ k ⇒ C(k, 2i + 1) ≡ k = −1   (mod p)
  (Pascal C(p, j+1) = C(p−1, j) + C(p−1, j+1) and LibFermat.prime_dvd_C. Used where Σ (x^?) coefficients from a binomial expansion are read mod p —
   agent3 lang/HasseCM, agent1 FinHasse*.)
  Lean 4 core only, no axioms.
-/
import lib.Fermat

namespace LibBinomAlt
open LibBinom LibMod LibZp

theorem next_of_one {k a b : Nat} (h : md (k + 1) (a + b) = 0) (ha : md (k + 1) a = 1) :
    md (k + 1) b = k := by
  have hp : 0 < k + 1 := pos k
  rw [md_add hp, ha] at h
  have hl := md_lt hp b
  generalize md (k + 1) b = r at h hl ⊢
  cases Nat.lt_or_ge r k with
  | inl hr =>
    rw [md_of_lt hp (show 1 + r < k + 1 by
      show (1 + r) + 1 ≤ k + 1
      exact Nat.succ_le_succ ((show 1 + r = r + 1 by lib_nat) ▸ hr))] at h
    exact absurd ((show 1 + r = r + 1 by lib_nat).symm.trans h) (fun e => Nat.noConfusion e)
  | inr hr => exact Nat.le_antisymm (Nat.le_of_lt_succ hl) hr

theorem next_of_neg {k a b : Nat} (hk : 1 ≤ k) (h : md (k + 1) (a + b) = 0) (ha : md (k + 1) a = k) :
    md (k + 1) b = 1 := by
  have hp : 0 < k + 1 := pos k
  rw [md_add hp, ha] at h
  have hl := md_lt hp b
  generalize md (k + 1) b = r at h hl ⊢
  cases r with
  | zero =>
    rw [show k + 0 = k by lib_nat, md_of_lt hp (Nat.lt_succ_self k)] at h
    rw [h] at hk; exact absurd hk (by decide)
  | succ s =>
    have hs : s < k := Nat.lt_of_succ_lt_succ hl
    rw [show k + (s + 1) = s + (k + 1) * 1 by lib_nat, md_add_mul hp, md_of_lt hp (Nat.lt_succ_of_lt hs)] at h
    rw [h]

variable {k : Nat}

/-- The sum of two adjacent coefficients is a multiple of p. -/
theorem pair_zero (hp : Prime1 k) (j : Nat) (hj : j < k) : md (k + 1) (C k j + C k (j + 1)) = 0 :=
  md_zero_of_dvd (pos k) (LibFermat.prime_dvd_C k hp j hj)

/-- **C(p − 1, j) ≡ (−1)^j (mod p).** -/
theorem binom_alt (hp : Prime1 k) (hk : 1 ≤ k) :
    ∀ i, (2 * i ≤ k → md (k + 1) (C k (2 * i)) = 1) ∧ (2 * i + 1 ≤ k → md (k + 1) (C k (2 * i + 1)) = k)
  | 0 => by
    have h0 : md (k + 1) (C k 0) = 1 := by
      rw [LibBinom.C_zero_right]; exact md_of_lt (pos k) (Nat.succ_le_succ hk)
    exact ⟨fun _ => h0, fun h1 => next_of_one (pair_zero hp 0 h1) h0⟩
  | i + 1 => by
    have ih := binom_alt hp hk i
    have hE : 2 * (i + 1) ≤ k → md (k + 1) (C k (2 * (i + 1))) = 1 := fun h => by
      have h1 : 2 * i + 1 < k := by
        show 2 * i + 1 + 1 ≤ k; exact (show 2 * (i + 1) = 2 * i + 1 + 1 by lib_nat) ▸ h
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by lib_nat]
      exact next_of_neg hk (pair_zero hp (2 * i + 1) h1) (ih.2 (Nat.le_of_lt h1))
    refine ⟨hE, fun h => ?_⟩
    have h1 : 2 * (i + 1) < k := by
      show 2 * (i + 1) + 1 ≤ k; exact h
    rw [show 2 * (i + 1) + 1 = 2 * (i + 1) + 1 by rfl]
    exact next_of_one (pair_zero hp (2 * (i + 1)) h1) (hE (Nat.le_of_lt h1))

end LibBinomAlt

#print axioms LibBinomAlt.next_of_one
#print axioms LibBinomAlt.next_of_neg
#print axioms LibBinomAlt.pair_zero
#print axioms LibBinomAlt.binom_alt
