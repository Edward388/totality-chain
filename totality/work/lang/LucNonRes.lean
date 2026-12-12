/-
  lang/LucNonRes — T43, cycle 527: for a prime ℓ = 4c + 3 there is m ∈ ℕ with (m² + 1)^((ℓ−1)/2) = −1 in 𝔽_ℓ.

  If every square plus one were a square (or 0), every k = 0, 1, 2, … would be a square, also −1 = ℓ − 1; but −1 is not a
  square for ℓ ≡ 3 (mod 4) (LucQ1.sq_sum_zero). Constructive, by induction on k with Euler's criterion (Euler.euler_pm,
  EulerHard.euler_hard).
    sq_or_found, nonres
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucQ1
import lang.ChebCong

namespace Cheb

open FTAChain ZMod

variable (c : Nat)

local notation "𝔽" => ring (2 * (2 * c) + 1 + 1)

theorem sq_or_found (hl : ∀ d, Dv d (2 * (2 * c) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * c) + 1 + 1 + 1) : ∀ k,
    (∃ y : Zp (2 * (2 * c) + 1 + 1), (𝔽).mul y y = emb (𝔽) k) ∨
    (∃ m : Nat, Frobenius.pw (𝔽) (emb (𝔽) (m * m + 1)) (2 * c + 1) = (𝔽).neg (𝔽).one)
  | 0 => Or.inl ⟨(𝔽).zero, by show _ = (𝔽).zero; lib_ring⟩
  | k + 1 => by
    rcases sq_or_found hl k with ⟨y, hy⟩ | hf
    · have hyM : emb (𝔽) y.val = y := by rw [emb_mk]; exact mk_val _ y
      have ht : emb (𝔽) (y.val * y.val + 1) = emb (𝔽) (k + 1) := by
        rw [emb_add, emb_mul, hyM, hy]; rfl
      by_cases h0 : emb (𝔽) (k + 1) = (𝔽).zero
      · exact Or.inl ⟨(𝔽).zero, by rw [h0]; lib_ring⟩
      · rw [← ht] at h0
        rcases Euler.euler_pm (2 * c) hl _ h0 with h | h
        · obtain ⟨z, hz⟩ := EulerHard.euler_hard (2 * c) hl _ h
          exact Or.inl ⟨z, by rw [hz, ht]⟩
        · exact Or.inr ⟨y.val, h⟩
    · exact Or.inr hf

theorem nonres (hl : ∀ d, Dv d (2 * (2 * c) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * c) + 1 + 1 + 1) :
    ∃ m : Nat, Frobenius.pw (𝔽) (emb (𝔽) (m * m + 1)) (2 * c + 1) = (𝔽).neg (𝔽).one := by
  rcases sq_or_found c hl (2 * (2 * c) + 1 + 1) with ⟨y, hy⟩ | h
  · exfalso
    have hm1 : emb (𝔽) (2 * (2 * c) + 1 + 1) = (𝔽).neg (𝔽).one := by
      have h0 := emb_self (2 * (2 * c) + 1 + 1)
      show emb (𝔽) (2 * (2 * c) + 1 + 1) = _
      calc _ = (𝔽).add (emb (𝔽) (2 * (2 * c) + 1 + 1 + 1)) ((𝔽).neg (𝔽).one) := by
            show _ = (𝔽).add ((𝔽).add (emb (𝔽) (2 * (2 * c) + 1 + 1)) (𝔽).one) ((𝔽).neg (𝔽).one); lib_ring
        _ = _ := by rw [h0]; lib_ring
    rw [hm1] at hy
    have hs : (𝔽).add ((𝔽).mul y y) ((𝔽).mul (𝔽).one (𝔽).one) = (𝔽).zero := by rw [hy]; lib_ring
    have h1 := (sq_sum_zero c hl y (𝔽).one hs).2
    exact Fp2Sqrt.two_ne (2 * c) (by rw [h1]; lib_ring)
  · exact h

end Cheb

#print axioms Cheb.sq_or_found
#print axioms Cheb.nonres
