/-
  lang/Split11e — T51 / G4 (b2), (E1b uniform) tool (U1c): **for an odd prime p ≠ 11 there are α, β ∈ 𝔽_p with
  α² + 11β² + 1 = 0** — the input of the splitting Λ/pΛ ≅ M₂(𝔽_p) (lang/Split11p).  The conic y² = −11x² − 1 has a
  point since −11 ≠ 0 and its discriminant −44 ≠ 0 (lang/Iso11.conic_exists, a character-sum count).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Iso11
import lang.CountP
import lang.G4Gen
import lib.RingTac

namespace Split11e

open FTAChain ZMod
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- **α² + 11β² + 1 = 0 is solvable (p odd, 11 ≠ 0).** -/
theorem exists_ab (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : castZ (𝔽) 11 ≠ (𝔽).zero) :
    ∃ al be : Zp (2 * m + 1 + 1),
      (𝔽).add ((𝔽).add ((𝔽).mul al al) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul be be))) (𝔽).one = (𝔽).zero := by
  have ha : (𝔽).neg (castZ (𝔽) 11) ≠ (𝔽).zero := fun e => h11 (by
    rw [show castZ (𝔽) 11 = (𝔽).neg ((𝔽).neg (castZ (𝔽) 11)) by lib_ring, e]
    lib_ring)
  have h2 := CountP.two_nz m hpr
  have h4 : (𝔽).mul (CountP.two m) (CountP.two m) ≠ (𝔽).zero := fun e => by
    rcases G4Gen.mul_eq_zero m hpr _ _ e with e1 | e1
    · exact h2 e1
    · exact h2 e1
  have hD : (𝔽).add ((𝔽).mul (𝔽).zero (𝔽).zero)
      ((𝔽).neg ((𝔽).mul ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one))
        ((𝔽).mul ((𝔽).neg (castZ (𝔽) 11)) ((𝔽).neg (𝔽).one)))) ≠ (𝔽).zero := fun e => by
    have e' : (𝔽).mul ((𝔽).mul (CountP.two m) (CountP.two m)) (castZ (𝔽) 11) = (𝔽).zero := by
      rw [show (𝔽).mul ((𝔽).mul (CountP.two m) (CountP.two m)) (castZ (𝔽) 11)
          = (𝔽).neg ((𝔽).add ((𝔽).mul (𝔽).zero (𝔽).zero)
            ((𝔽).neg ((𝔽).mul ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one))
              ((𝔽).mul ((𝔽).neg (castZ (𝔽) 11)) ((𝔽).neg (𝔽).one))))) by unfold CountP.two; lib_ring, e]
      lib_ring
    rcases G4Gen.mul_eq_zero m hpr _ _ e' with e1 | e1
    · exact h4 e1
    · exact h11 e1
  obtain ⟨x, y, hxy⟩ := Iso11.conic_exists m hpr ((𝔽).neg (castZ (𝔽) 11)) (𝔽).zero ((𝔽).neg (𝔽).one) ha hD
  refine ⟨y, x, ?_⟩
  rw [hxy]
  lib_ring

end Split11e

#print axioms Split11e.exists_ab
