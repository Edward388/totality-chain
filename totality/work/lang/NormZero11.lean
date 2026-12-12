/-
  lang/NormZero11 — T51 / G4 (b2), (E1b uniform) step (U1′), inert primes: **if −11 is not a square in 𝔽_p then
  N x = x₁² + x₁x₂ + 3x₂² = 0 in 𝔽_p forces x = 0** (4 N x = (2x₁ + x₂)² + 11 x₂²; x₂ ≠ 0 would make −11 a square).
  So at an inert p a vector (α, β) of Λ/pΛ with N α + N β = 0 either has N β ≠ 0 (one ideal I_c, lang/CUnique11) or
  β = 0, hence N α = 0, α = 0 (x ∈ pΛ: all p + 1 ideals).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CUnique11
import lang.CountP
import lang.G4Gen
import lib.RingTac

namespace NormZero11

open FTAChain ZMod
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- **N x = 0, −11 a non-square ⇒ x = 0.** -/
theorem norm_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hns : ∀ t : Zp (2 * m + 1 + 1), (𝔽).mul t t ≠ castZ (𝔽) (-11))
    (x1 x2 : Zp (2 * m + 1 + 1)) (h : CUnique11.nO m (x1, x2) = (𝔽).zero) :
    x1 = (𝔽).zero ∧ x2 = (𝔽).zero := by
  have h' : (𝔽).add ((𝔽).add ((𝔽).mul x1 x1) ((𝔽).mul x1 x2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul x2 x2)) = (𝔽).zero := h
  have e4 : (𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) x1) x2) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) x1) x2))
      ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul x2 x2)) = (𝔽).zero := by
    calc _ = (𝔽).mul (castZ (𝔽) 4) ((𝔽).add ((𝔽).add ((𝔽).mul x1 x1) ((𝔽).mul x1 x2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul x2 x2))) := by
          lib_ring
      _ = (𝔽).zero := by rw [h']; lib_ring
  have h2 : x2 = (𝔽).zero := by
    by_cases hx2 : x2 = (𝔽).zero
    · exact hx2
    exfalso
    have hu := inv_exists (2 * m + 1) hpr x2 hx2
    apply hns ((𝔽).mul (Frobenius.pw (𝔽) x2 (2 * m + 1)) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) x1) x2))
    calc _ = (𝔽).add ((𝔽).mul ((𝔽).mul (Frobenius.pw (𝔽) x2 (2 * m + 1)) (Frobenius.pw (𝔽) x2 (2 * m + 1)))
              ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) x1) x2) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) x1) x2))
                ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul x2 x2))))
            ((𝔽).mul (castZ (𝔽) (-11)) ((𝔽).mul ((𝔽).mul (Frobenius.pw (𝔽) x2 (2 * m + 1)) x2)
              ((𝔽).mul (Frobenius.pw (𝔽) x2 (2 * m + 1)) x2))) := by lib_ring
      _ = castZ (𝔽) (-11) := by rw [e4, hu]; lib_ring
  refine ⟨?_, h2⟩
  rw [h2] at e4
  have e : (𝔽).mul (CountP.two m) ((𝔽).mul (CountP.two m) ((𝔽).mul x1 x1)) = (𝔽).zero := by
    calc _ = (𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) x1) (𝔽).zero) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) x1) (𝔽).zero))
          ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul (𝔽).zero (𝔽).zero)) := by unfold CountP.two; lib_ring
      _ = (𝔽).zero := e4
  have h2nz := CountP.two_nz m hpr
  rcases G4Gen.mul_eq_zero m hpr _ _ e with e1 | e1
  · exact absurd e1 h2nz
  · rcases G4Gen.mul_eq_zero m hpr _ _ e1 with e2 | e2
    · exact absurd e2 h2nz
    · rcases G4Gen.mul_eq_zero m hpr _ _ e2 with e3 | e3
      · exact e3
      · exact e3

end NormZero11

#print axioms NormZero11.norm_zero
