/-
  lang/LucMix — T43, cycle 516: prime factors r ≡ 1 (mod 4) of F(n) = |ψ_ℓ(n + i)|² are ≡ ±1 (mod ℓ) (K2 complete for r ≡ 1 mod 4).

    k2_full     r = 2m + 3 ≡ 1 (mod 4) prime, r | F(n), ℓ = 2d + 1 prime  ⇒  ℓ | r − 1, ℓ | r + 1, or ℓ·1 = 0 in 𝔽_r
  (LucGaussZ.k2_one gives a root n̄ ± ι of f_d in 𝔽_r; ChebRoot.root.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.LucGaussZ
import lang.ChebRoot
import lang.Fp2Sqrt

namespace Cheb

open FTAChain ZMod LibRing LibInt

theorem k2_full (m n d N j : Nat) (hpr : ∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1)
    (h4 : ∃ k, m + 1 = 2 * k) (hl : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).2 = Int.ofNat N)
    (hr : Dv (2 * m + 1 + 1 + 1) N) :
    Dv (j + 1 + 1) (2 * m + 1 + 1) ∨ Dv (j + 1 + 1) (2 * m + 1 + 1 + 1 + 1) ∨
      geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
  obtain ⟨ι, _, h⟩ := k2_one m n d N hpr h4 hN hr
  rcases h with h | h
  · exact root m hpr j d hl hjd (Fp2Sqrt.two_ne m) _ h
  · exact root m hpr j d hl hjd (Fp2Sqrt.two_ne m) _ h

end Cheb

#print axioms Cheb.k2_full
