/-
  lang/TwoNorm2Split — T43, cycle 135: −2 is a square mod p for p ≡ 1, 3 (mod 8), so p = u² + 2v² (Fermat).

    neg2_sq_1     p = 8b + 9: −2 = (i·w)², i² = −1 (GaussSplit), w² = 2 (TwoSupp)
    neg2_sq_3     p = 8b + 3: (−2)^((p−1)/2) = (−1)^h·2^h = (−1)(−1) = 1 (neither −1 nor 2 is a square), Euler
    fermat_1, fermat_3   p = u² + 2v²
  GL1 for ℚ(√−2): the primes p ≡ 1, 3 (mod 8) split and are norms from ℤ[√−2].

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwoNorm2
import lang.Inf3mod8

namespace TwoNorm2Split

open FTAChain ZMod YMChain TwoSupp

theorem neg2_sq_1 (b : Nat) (hpr : ∀ d, Dv d (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1)) :
    ∃ z, (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul z z = (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).neg ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one) := by
  match GaussSplit.split_one_mod_four (2 * b + 1) hpr with
  | ⟨i, hi⟩ =>
    have e : (b + 1 + (b + 1)) + ((b + 1 + (b + 1)) + 0) + ((b + 1 + (b + 1)) + ((b + 1 + (b + 1)) + 0)) + 1 = (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) := by lib_nat
    match two_8m1 b (by rw [e]; exact ⟨⟨_, rfl⟩, hpr⟩) with
    | ⟨w0, hw0⟩ =>
      rw [e] at hw0
      have hw := Inf3mod8.rem_sq (2 * (2 * (2 * b + 1) + 1) + 1) w0 hw0
      rw [Inf3mod8.two_eq] at hw
      refine ⟨(ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul i (mk _ w0), ?_⟩
      rw [show (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul i (mk _ w0)) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul i (mk _ w0)) = (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul i i) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul (mk _ w0) (mk _ w0)) by lib_ring,
        hi, hw]
      lib_ring

theorem neg2_sq_3 (b : Nat) (hpr : ∀ d, Dv d (2 * (4 * b) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (4 * b) + 1 + 1 + 1)) :
    ∃ z, (ring (2 * (4 * b) + 1 + 1)).mul z z = (ring (2 * (4 * b) + 1 + 1)).neg ((ring (2 * (4 * b) + 1 + 1)).add (ring (2 * (4 * b) + 1 + 1)).one (ring (2 * (4 * b) + 1 + 1)).one) := by
  have h2ne : (ring (2 * (4 * b) + 1 + 1)).add (ring (2 * (4 * b) + 1 + 1)).one (ring (2 * (4 * b) + 1 + 1)).one ≠ (ring (2 * (4 * b) + 1 + 1)).zero := Fp2Sqrt.two_ne (4 * b)
  have hm2 : (ring (2 * (4 * b) + 1 + 1)).neg ((ring (2 * (4 * b) + 1 + 1)).add (ring (2 * (4 * b) + 1 + 1)).one (ring (2 * (4 * b) + 1 + 1)).one) ≠ (ring (2 * (4 * b) + 1 + 1)).zero := fun e => h2ne (by
    rw [← DetChain.neg_neg' (ring (2 * (4 * b) + 1 + 1)) ((ring (2 * (4 * b) + 1 + 1)).add (ring (2 * (4 * b) + 1 + 1)).one (ring (2 * (4 * b) + 1 + 1)).one), e]; exact (DetChain.neg_unique (ring (2 * (4 * b) + 1 + 1)) _ _ ((ring (2 * (4 * b) + 1 + 1)).zero_add _)).symm)
  -- 2^h = −1
  have h2 : Frobenius.pw (ring (2 * (4 * b) + 1 + 1)) ((ring (2 * (4 * b) + 1 + 1)).add (ring (2 * (4 * b) + 1 + 1)).one (ring (2 * (4 * b) + 1 + 1)).one) (4 * b + 1) = (ring (2 * (4 * b) + 1 + 1)).neg (ring (2 * (4 * b) + 1 + 1)).one := by
    cases Euler.euler_pm (4 * b) hpr _ h2ne with
    | inr h => exact h
    | inl h =>
      exfalso
      match EulerHard.euler_hard (4 * b) hpr _ h with
      | ⟨y, hy⟩ =>
        have e : (b + b) + ((b + b) + 1) + ((b + b) + ((b + b) + 1)) + 1 = (2 * (4 * b) + 1 + 1 + 1) := by lib_nat
        apply two_8m3 b (by rw [e]; exact ⟨⟨_, rfl⟩, hpr⟩)
        refine ⟨y.val, ?_⟩
        rw [e]
        apply Inf3mod8.sq_rem (2 * (4 * b) + 1) y.val
        rw [mk_val, hy, Inf3mod8.two_eq]
  -- (−1)^h = −1
  have hm1 : Frobenius.pw (ring (2 * (4 * b) + 1 + 1)) ((ring (2 * (4 * b) + 1 + 1)).neg (ring (2 * (4 * b) + 1 + 1)).one) (4 * b + 1) = (ring (2 * (4 * b) + 1 + 1)).neg (ring (2 * (4 * b) + 1 + 1)).one := by
    rw [show 4 * b + 1 = 2 * (2 * b) + 1 by lib_nat]
    exact TwoPower.negone_odd' (2 * (4 * b) + 1) (2 * b)
  have h : Frobenius.pw (ring (2 * (4 * b) + 1 + 1)) ((ring (2 * (4 * b) + 1 + 1)).neg ((ring (2 * (4 * b) + 1 + 1)).add (ring (2 * (4 * b) + 1 + 1)).one (ring (2 * (4 * b) + 1 + 1)).one)) (4 * b + 1) = (ring (2 * (4 * b) + 1 + 1)).one := by
    rw [show (ring (2 * (4 * b) + 1 + 1)).neg ((ring (2 * (4 * b) + 1 + 1)).add (ring (2 * (4 * b) + 1 + 1)).one (ring (2 * (4 * b) + 1 + 1)).one) = (ring (2 * (4 * b) + 1 + 1)).mul ((ring (2 * (4 * b) + 1 + 1)).neg (ring (2 * (4 * b) + 1 + 1)).one) ((ring (2 * (4 * b) + 1 + 1)).add (ring (2 * (4 * b) + 1 + 1)).one (ring (2 * (4 * b) + 1 + 1)).one) by lib_ring,
      Frobenius.pw_mul, hm1, h2]
    lib_ring
  exact EulerHard.euler_hard (4 * b) hpr _ h

theorem fermat_1 (b : Nat) (hpr : ∀ d, Dv d (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1)) : ∃ u v, u * u + 2 * (v * v) = (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) :=
  match neg2_sq_1 b hpr with
  | ⟨z, hz⟩ => TwoNorm2.norm2 _ hpr z hz

theorem fermat_3 (b : Nat) (hpr : ∀ d, Dv d (2 * (4 * b) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (4 * b) + 1 + 1 + 1)) : ∃ u v, u * u + 2 * (v * v) = (2 * (4 * b) + 1 + 1 + 1) :=
  match neg2_sq_3 b hpr with
  | ⟨z, hz⟩ => TwoNorm2.norm2 _ hpr z hz

end TwoNorm2Split

#print axioms TwoNorm2Split.neg2_sq_1
#print axioms TwoNorm2Split.neg2_sq_3
#print axioms TwoNorm2Split.fermat_1
#print axioms TwoNorm2Split.fermat_3
