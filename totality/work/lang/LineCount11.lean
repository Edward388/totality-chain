/-
  lang/LineCount11 — T51 / G4 (b2), (E1b uniform) step (U1d), pointwise: **for x ∈ Λ with p | N x, the number of the
  p + 1 left ideals of norm p containing x is 1, or p + 1 when x ∈ pΛ.**  In 𝔽_p with α² + 11β² = −1, for the
  coordinates p₀ = 2a₁ + a₂, q = a₂, r = 2b₁ + b₂, s = b₂ of x and Y = Y(x) (lang/Split11p):
    p₀² + 11q² + r² + 11s² = 0 (i.e. 4 N x ≡ 0)  ⇒  lines(Y) = 1 if (p₀, q, r, s) ≠ 0, and p + 1 if it is 0.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.PLine11
import lang.Split11p
import lib.RingTac

namespace LineCount11

open FTAChain ZMod
open LibRing (castZ)
open Split11p (y11 y12 y21 y22)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- **the pointwise line count.** -/
theorem lines_Y (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (al be p0 q r s h2 h11 : Zp (2 * m + 1 + 1))
    (hh2 : (𝔽).mul (castZ (𝔽) 2) h2 = (𝔽).one) (hh11 : (𝔽).mul (castZ (𝔽) 11) h11 = (𝔽).one)
    (hab : (𝔽).add ((𝔽).add ((𝔽).mul al al) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul be be))) (𝔽).one = (𝔽).zero)
    (hN : (𝔽).add ((𝔽).add ((𝔽).mul p0 p0) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul q q)))
      ((𝔽).add ((𝔽).mul r r) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul s s))) = (𝔽).zero) :
    PLine11.lines m (y11 (𝔽) al be p0 r s) (y12 (𝔽) al be q r s) (y21 (𝔽) al be q r s) (y22 (𝔽) al be p0 r s)
      = if p0 = (𝔽).zero ∧ q = (𝔽).zero ∧ r = (𝔽).zero ∧ s = (𝔽).zero
        then ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 else 1 := by
  by_cases hz : p0 = (𝔽).zero ∧ q = (𝔽).zero ∧ r = (𝔽).zero ∧ s = (𝔽).zero
  · rw [FiniteRecChain.ite_pos' _ _ hz]
    obtain ⟨e0, e1, e2, e3⟩ := hz
    rw [e0, e1, e2, e3]
    have z11 : y11 (𝔽) al be (𝔽).zero (𝔽).zero (𝔽).zero = (𝔽).zero := by unfold y11; lib_ring
    have z12 : y12 (𝔽) al be (𝔽).zero (𝔽).zero (𝔽).zero = (𝔽).zero := by unfold y12; lib_ring
    have z21 : y21 (𝔽) al be (𝔽).zero (𝔽).zero (𝔽).zero = (𝔽).zero := by unfold y21; lib_ring
    have z22 : y22 (𝔽) al be (𝔽).zero (𝔽).zero (𝔽).zero = (𝔽).zero := by unfold y22; lib_ring
    rw [z11, z12, z21, z22]
    exact PLine11.zero_lines m hpr
  · rw [FiniteRecChain.ite_neg' _ _ hz]
    have hdet : (𝔽).add ((𝔽).mul (y11 (𝔽) al be p0 r s) (y22 (𝔽) al be p0 r s))
        ((𝔽).neg ((𝔽).mul (y12 (𝔽) al be q r s) (y21 (𝔽) al be q r s))) = (𝔽).zero := by
      rw [Split11p.det_Y]
      have eX : (𝔽).add ((𝔽).mul al al) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul be be)) = (𝔽).neg (𝔽).one := by
        rw [show (𝔽).add ((𝔽).mul al al) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul be be))
            = (𝔽).add ((𝔽).add ((𝔽).add ((𝔽).mul al al) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul be be))) (𝔽).one)
              ((𝔽).neg (𝔽).one) by lib_ring, hab]
        lib_ring
      rw [eX]
      calc _ = (𝔽).add ((𝔽).add ((𝔽).mul p0 p0) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul q q)))
            ((𝔽).add ((𝔽).mul r r) ((𝔽).mul (castZ (𝔽) 11) ((𝔽).mul s s))) := by lib_ring
        _ = (𝔽).zero := hN
    have hX : ¬ (y11 (𝔽) al be p0 r s = (𝔽).zero ∧ y12 (𝔽) al be q r s = (𝔽).zero ∧
        y21 (𝔽) al be q r s = (𝔽).zero ∧ y22 (𝔽) al be p0 r s = (𝔽).zero) := fun ⟨f11, f12, f21, f22⟩ => by
      obtain ⟨c0, c1, c2, c3⟩ := Split11p.coords (𝔽) al be p0 q r s h2 h11 hh2 hh11 hab
      apply hz
      rw [f11, f22] at c0
      rw [f21, f12] at c1
      rw [f11, f22, f21, f12] at c2 c3
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [c0]; lib_ring
      · rw [c1]; lib_ring
      · rw [c2]; lib_ring
      · rw [c3]; lib_ring
    exact PLine11.one_line m hpr _ _ _ _ hdet hX

end LineCount11

#print axioms LineCount11.lines_Y
