/-
  lib/InfDemo.lean — T46 shared library, cycle 223: use of InfTemplate — there are infinitely many primes ≡ 2 (mod 3) and ≡ 3 (mod 4).

    inf_2mod3        ∀ B, ∃ prime q > B, q ≡ 2 (mod 3)        (N_B = 3·B! − 1)
    inf_3mod4        ∀ B, ∃ prime q > B, q ≡ 3 (mod 4)        (N_B = 4·B! − 1)
  Lean 4 core only, no axioms.
-/
import lib.InfTemplate

namespace LibInfDemo
open LibMod LibPrimePow LibWilsonC LibInfT

theorem fact_pos : ∀ B, 1 ≤ fact B
  | 0 => Nat.le_refl 1
  | B + 1 => by
    show 1 ≤ fact B * (B + 1)
    have := fact_pos B
    obtain ⟨d, hd⟩ := LibNatSub.le_ex this
    rw [hd]; lib_nat_le

/-- Form c·B! − 1: N + 1 = B!·c, N mod c = c − 1. -/
theorem shape {c : Nat} (hc : 2 ≤ c) (B : Nat) :
    0 < c * fact B - 1 ∧ (c * fact B - 1) + 1 = fact B * c ∧ md c (c * fact B - 1) = c - 1 := by
  obtain ⟨f, hf⟩ := LibNatSub.le_ex (fact_pos B)
  obtain ⟨e, he⟩ := LibNatSub.le_ex hc
  rw [hf, he]
  have h1 : (2 + e) * (1 + f) - 1 = (2 + e) * f + (1 + e) := by
    rw [show (2 + e) * (1 + f) = ((2 + e) * f + (1 + e)) + 1 by lib_nat]
    exact LibNatSub.add_sub_r _ 1
  have h2 : 2 + e - 1 = 1 + e := by rw [show 2 + e = (1 + e) + 1 by lib_nat]; exact LibNatSub.add_sub_r _ 1
  rw [h1, h2]
  refine ⟨by show 0 + 1 ≤ (2 + e) * f + (1 + e); lib_nat_le, by lib_nat, ?_⟩
  exact (md_unique (show 1 + e + 1 ≤ 2 + e by lib_nat_le) (by lib_nat : (2 + e) * f + (1 + e) = (2 + e) * f + (1 + e))).1

/-- If c ∣ N + 1, a prime factor q of N has nonzero residue (c prime). -/
theorem res_ne_zero {c q N M : Nat} (hc : Prime c) (hq : Prime q) (hd : q ∣ N) (hN : N + 1 = M * c) :
    md c q ≠ 0 := fun h0 => by
  have hcq : c ∣ q := dvd_of_md_zero h0
  cases hq.2 c hcq with
  | inl e => rw [e] at hc; exact Nat.lt_irrefl 1 hc.1
  | inr e =>
    rw [← e] at hd
    have h1 : c ∣ 1 := LibPhiMul.dvd_cancel_add (by rw [hN]; exact ⟨M, by lib_nat⟩) hd
    have := LibGcd.dvd_one' h1; rw [this] at hc; exact Nat.lt_irrefl 1 hc.1

theorem inf_2mod3 : ∀ B, ∃ q, Prime q ∧ B < q ∧ md 3 q = 2 := by
  have h3 : Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
  refine inf_template (m := 3) (r := 2) (by decide) (fun B => 3 * fact B - 1)
    (fun B => (shape (by decide) B).1) (fun B => by rw [(shape (by decide) B).2.2]; decide)
    (fun B => ⟨3, Or.inr (shape (by decide) B).2.1⟩) (fun B q hq hd => ?_)
  have h0 := res_ne_zero h3 hq hd (shape (by decide) B).2.1
  have hl := md_lt (show 0 < 3 by decide) q
  generalize md 3 q = r at h0 hl ⊢
  have : ∀ r, r < 3 → r ≠ 0 → r = 1 ∨ r = 2 := by decide
  exact this r hl h0

theorem inf_3mod4 : ∀ B, ∃ q, Prime q ∧ B < q ∧ md 4 q = 3 := by
  have h2 : Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
  refine inf_template (m := 4) (r := 3) (by decide) (fun B => 4 * fact B - 1)
    (fun B => (shape (by decide) B).1) (fun B => by rw [(shape (by decide) B).2.2]; decide)
    (fun B => ⟨4, Or.inr (shape (by decide) B).2.1⟩) (fun B q hq hd => ?_)
  -- q odd: q ∣ N and N + 1 = B!·4 = B!·2·2
  have hodd : md 2 q ≠ 0 := res_ne_zero (M := fact B * 2) h2 hq hd (by rw [(shape (by decide) B).2.1]; lib_nat)
  -- md 4 q is 1 or 3 (md 2 (md 4 q) = md 2 q)
  have e : md 2 (md 4 q) = md 2 q := by
    have hs := spec 4 q
    conv => rhs; rw [hs]
    rw [show 4 * dv 4 q + md 4 q = md 4 q + 2 * (2 * dv 4 q) by lib_nat, md_add_mul (show 0 < 2 by decide)]
  have hl := md_lt (show 0 < 4 by decide) q
  rw [← e] at hodd
  generalize md 4 q = r at hodd hl ⊢
  have : ∀ r, r < 4 → md 2 r ≠ 0 → r = 1 ∨ r = 3 := by decide
  exact this r hl hodd

end LibInfDemo

#print axioms LibInfDemo.inf_2mod3
#print axioms LibInfDemo.inf_3mod4

#print axioms LibInfDemo.fact_pos
#print axioms LibInfDemo.shape
#print axioms LibInfDemo.res_ne_zero
