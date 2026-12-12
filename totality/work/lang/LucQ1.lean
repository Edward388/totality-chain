/-
  lang/LucQ1 — T43, cycle 524: in 𝔽_r with r ≡ 3 (mod 4), a² + b² = 0 forces a = b = 0; hence a prime r ≡ 3 (mod 4), r ≠ ℓ,
  never divides F(n) = |ψ_ℓ(n + i)|² when ℓ ≡ 3 (mod 4).

    sq_sum_zero   r = 4e + 3 prime, a² + b² = 0 in 𝔽_r ⇒ a = 0 ∧ b = 0      (b ≠ 0 would give (a/b)² = −1, but (−1)^((r−1)/2) = −1)
    no_r3         r = 4e + 3, ℓ = 4c + 3 primes, r ≠ ℓ, r | F(n) ⇒ False   (LucGaussZ.red_sum, LucK5.k5)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucK5
import lang.LucGaussZ

namespace Cheb

open FTAChain ZMod LibRing LibInt

variable (e : Nat)

local notation "𝔽" => ring (2 * (2 * e) + 1 + 1)

theorem sq_sum_zero (hpr : ∀ d, Dv d (2 * (2 * e) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * e) + 1 + 1 + 1)
    (a b : Zp (2 * (2 * e) + 1 + 1)) (h : (𝔽).add ((𝔽).mul a a) ((𝔽).mul b b) = (𝔽).zero) : a = (𝔽).zero ∧ b = (𝔽).zero := by
  have hb : b = (𝔽).zero := by
    by_cases hb0 : b = (𝔽).zero
    · exact hb0
    · exfalso
      have hinv := inv_exists (2 * (2 * e) + 1) hpr b hb0
      generalize Frobenius.pw (𝔽) b (2 * (2 * e) + 1) = v at hinv
      -- y = a·v, y² = −1
      have hy : (𝔽).mul ((𝔽).mul a v) ((𝔽).mul a v) = (𝔽).neg (𝔽).one := by
        calc _ = (𝔽).add ((𝔽).mul ((𝔽).mul v v) ((𝔽).add ((𝔽).mul a a) ((𝔽).mul b b)))
              ((𝔽).neg ((𝔽).mul ((𝔽).mul v b) ((𝔽).mul v b))) := by lib_ring
          _ = _ := by rw [h, hinv]; lib_ring
      have hy0 : (𝔽).mul a v ≠ (𝔽).zero := fun e0 => by
        rw [e0] at hy
        have hz : (𝔽).neg (𝔽).one = (𝔽).zero := hy.symm.trans (by lib_ring)
        exact Fp2Sqrt.two_ne (2 * e) (by
          calc (𝔽).add (𝔽).one (𝔽).one = (𝔽).add ((𝔽).neg ((𝔽).neg (𝔽).one)) ((𝔽).neg ((𝔽).neg (𝔽).one)) := by lib_ring
            _ = (𝔽).add ((𝔽).neg (𝔽).zero) ((𝔽).neg (𝔽).zero) := by rw [hz]
            _ = (𝔽).zero := by lib_ring)
      have hu := unit_pow (2 * (2 * e) + 1) hpr _ hy0
      have hex : Frobenius.pw (𝔽) ((𝔽).mul a v) (2 * (2 * e) + 1 + 1) = Frobenius.pw (𝔽) (Frobenius.pw (𝔽) ((𝔽).mul a v) 2) (2 * e + 1) := by
        rw [TwoPower.pwpow]; exact congrArg (Frobenius.pw (𝔽) ((𝔽).mul a v)) (by lib_nat)
      rw [hex] at hu
      have h2 : Frobenius.pw (𝔽) ((𝔽).mul a v) 2 = (𝔽).neg (𝔽).one := by
        rw [← hy]; show (𝔽).mul ((𝔽).mul (𝔽).one _) _ = _; lib_ring
      rw [h2, pw_m1] at hu
      exact Fp2Sqrt.two_ne (2 * e) (by
        calc (𝔽).add (𝔽).one (𝔽).one = (𝔽).add (𝔽).one ((𝔽).neg (𝔽).one) := by rw [hu]
          _ = (𝔽).zero := by lib_ring)
  refine ⟨?_, hb⟩
  rw [hb] at h
  rcases nozd (2 * (2 * e) + 1) hpr a a (by rw [← h]; lib_ring) with h' | h'
  · exact h'
  · exact h'

theorem no_r3 (c n N : Nat) (hpr : ∀ d, Dv d (2 * (2 * e) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * e) + 1 + 1 + 1)
    (hl : ∀ d, Dv d (2 * (2 * c) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * c) + 1 + 1 + 1)
    (hlr : Dv (2 * (2 * c) + 1 + 1 + 1) (2 * (2 * e) + 1 + 1 + 1) → False)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) (2 * c + 1)).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) (2 * c + 1)).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) (2 * c + 1)).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) (2 * c + 1)).2 = Int.ofNat N)
    (hr : Dv (2 * (2 * e) + 1 + 1 + 1) N) : False := by
  have hs := red_sum (2 * (2 * e) + 1 + 1) n (2 * c + 1) N hN hr
  obtain ⟨h1, h2⟩ := sq_sum_zero e hpr _ _ hs
  exact k5 e c hpr hl hlr (castN (𝔽) n) (Prod.ext h1 h2)

end Cheb

#print axioms Cheb.sq_sum_zero
#print axioms Cheb.no_r3
