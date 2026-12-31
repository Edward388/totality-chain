/-
  lib/ZpField.lean — T46 shared library, cycle 17: ℤ/p is a field.

  If p = k + 1 is prime (its only divisors are 1 and p), then in LibMod.znR k
    zp_noZD     no zero divisors (DetChain.NoZD (znR k))       — so LibPoly.roots_lt, LibPolyFactor.factor_all apply over 𝔽_p
    zp_inv      x ≠ 0 ⇒ ∃ y, x · y = 1
    val_zero    x = 0 ↔ x.val = 0
  Euclid (LibGcd.euclid_prime) and modular inverse (LibCRT.inv_mod).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRT

namespace LibZp
open LibMod

variable (k : Nat)

/-- p = k + 1 is prime. -/
def Prime1 : Prop := ∀ d, d ∣ k + 1 → d = 1 ∨ d = k + 1

theorem zero_val : ((znR k).zero).val = 0 := rfl

theorem eq_zero_of_val {x : ZN k} (h : x.val = 0) : x = (znR k).zero := ext k (h.trans (zero_val k).symm)

theorem val_of_eq_zero {x : ZN k} (h : x = (znR k).zero) : x.val = 0 := by rw [h]; rfl

/-- p ∣ v, v < p ⇒ v = 0. -/
theorem zero_of_dvd_lt {v : Nat} (hv : v < k + 1) (h : k + 1 ∣ v) : v = 0 := by
  have := md_zero_of_dvd (pos k) h
  rw [md_of_lt (pos k) hv] at this
  exact this

/-- **No zero divisors.** -/
theorem zp_noZD (hp : Prime1 k) : DetChain.NoZD (znR k) := by
  intro x y h
  have h0 : md (k + 1) (x.val * y.val) = 0 := val_of_eq_zero k h
  have hd : k + 1 ∣ x.val * y.val := dvd_of_md_zero h0
  cases LibGcd.euclid_prime hp hd with
  | inl hx => exact Or.inl (eq_zero_of_val k (zero_of_dvd_lt k x.property hx))
  | inr hy => exact Or.inr (eq_zero_of_val k (zero_of_dvd_lt k y.property hy))

/-- **Inverse.** -/
theorem zp_inv (hp : Prime1 k) (x : ZN k) (hx : x ≠ (znR k).zero) : ∃ y, (znR k).mul x y = (znR k).one := by
  have hc : ∀ d, d ∣ x.val → d ∣ k + 1 → d = 1 := by
    intro d d1 d2
    cases hp d d2 with
    | inl h1 => exact h1
    | inr hpd =>
      rw [hpd] at d1
      exact absurd (eq_zero_of_val k (zero_of_dvd_lt k x.property d1)) hx
  obtain ⟨s, hs⟩ := LibCRT.inv_mod (pos k) hc
  refine ⟨mk k s, ext k ?_⟩
  show md (k + 1) (x.val * md (k + 1) s) = md (k + 1) 1
  rw [md_mul_r (pos k), hs]

/-- Test: in 𝔽_7 the inverse of 3 is 5. -/
example : ((znR 6).mul (mk 6 3) (mk 6 5)).val = ((znR 6).one).val := rfl

end LibZp

#print axioms LibZp.zp_noZD
#print axioms LibZp.zp_inv

#print axioms LibZp.zero_val
#print axioms LibZp.eq_zero_of_val
#print axioms LibZp.val_of_eq_zero
#print axioms LibZp.zero_of_dvd_lt
