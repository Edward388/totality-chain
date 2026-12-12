/-
  lang/Polar11 — T51 / G4 (b2), (E1b uniform) step (U2b), the 𝔽_p core of polarisation: for b = b₁ + b₂θ ∈ O,
  Tr b = 2b₁ + b₂ and Tr(bθ̄)-type value b₁ − 5b₂ both ≡ 0 (mod p), p ≠ 11 ⇒ b ≡ 0 (mod p):
    (2b₁ + b₂) − 2(b₁ − 5b₂) = 11 b₂.
  Used to show that a Hermitian form whose values on a lattice are all divisible by p has its middle coefficient
  divisible by p, so the form divided by p is integral.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.G4Gen
import lib.RingTac

namespace Polar11

open FTAChain ZMod
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- **2b₁ + b₂ = 0, b₁ − 5b₂ = 0, 11 ≠ 0 ⇒ b₁ = b₂ = 0 in 𝔽_p.** -/
theorem polar (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : castZ (𝔽) 11 ≠ (𝔽).zero) (b1 b2 : Zp (2 * m + 1 + 1))
    (hu : (𝔽).add ((𝔽).mul (castZ (𝔽) 2) b1) b2 = (𝔽).zero)
    (hv : (𝔽).add b1 ((𝔽).mul (castZ (𝔽) (-5)) b2) = (𝔽).zero) :
    b1 = (𝔽).zero ∧ b2 = (𝔽).zero := by
  have e : (𝔽).mul (castZ (𝔽) 11) b2 = (𝔽).zero := by
    calc (𝔽).mul (castZ (𝔽) 11) b2
        = (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) b1) b2)
            ((𝔽).mul (castZ (𝔽) (-2)) ((𝔽).add b1 ((𝔽).mul (castZ (𝔽) (-5)) b2))) := by lib_ring
      _ = (𝔽).zero := by rw [hu, hv]; lib_ring
  have h2 : b2 = (𝔽).zero := by
    rcases G4Gen.mul_eq_zero m hpr _ _ e with e1 | e1
    · exact absurd e1 h11
    · exact e1
  refine ⟨?_, h2⟩
  calc b1 = (𝔽).add ((𝔽).add b1 ((𝔽).mul (castZ (𝔽) (-5)) b2)) ((𝔽).mul (castZ (𝔽) 5) b2) := by lib_ring
    _ = (𝔽).zero := by rw [hv, h2]; lib_ring

end Polar11

#print axioms Polar11.polar
