/-
  bsd/LowerShift.lean — BSD goal T39F-E4-5a (a lowering at u = p only depends on (r, s, t) modulo (p^2, p, p^3)):
  if (r, s, t) gives integral coefficients with u = p (Low E p r s t, the condition of Open.BSDF.LowerAt E p 1),
  so do (r, s + p σ, t), (r, s, t + p^3 τ) and (r + p^2 ρ, s, t + p^2 ρ s). The new quotients are explicit:
  each new numerator minus p^i times its quotient is the old one plus multiples of the lower ones.
    comb          X' - Y' = (X - Y) + k1 (X1 - Y1) + k2 (X2 - Y2) and three equations give X' = Y'
    Low           the condition
    shift_s, shift_t, shift_r   the three shifts
  Lean 4 core plus stmt/bsdf/Curve, lib/IntRing. Proofs by hand.
-/
import stmt.bsdf.Curve
import lib.IntRing

namespace LowerShift
open LibInt Open.BSDF

/-- **Equal by a combination of three equations.** -/
theorem comb {X Y X1 Y1 X2 Y2 X' Y' : Int} (k1 k2 : Int) (e : X = Y) (e1 : X1 = Y1) (e2 : X2 = Y2)
    (d : X' - Y' = (X - Y) + k1 * (X1 - Y1) + k2 * (X2 - Y2)) : X' = Y' := by
  rw [e, e1, e2] at d
  have z : (Y - Y) + k1 * (Y1 - Y1) + k2 * (Y2 - Y2) = 0 := by lib_int
  rw [z] at d
  have w : X' = (X' - Y') + Y' := by lib_int
  rw [w, d]
  lib_int

/-- The change of variables (r, s, t) with u = p gives integral coefficients (LowerAt with k = 1, u = p). -/
def Low (E : WCurve) (p r s t : Int) : Prop :=
  p ∣ E.a1 + 2 * (s) ∧ p * p ∣ E.a2 - (s) * E.a1 + 3 * (r) - (s) * (s) ∧ p * p * p ∣ E.a3 + (r) * E.a1 + 2 * (t) ∧
  p * p * p * p ∣ E.a4 - (s) * E.a3 + 2 * (r) * E.a2 - ((t) + (r) * (s)) * E.a1 + 3 * (r) * (r) - 2 * (s) * (t) ∧ p * p * p * p * p * p ∣ E.a6 + (r) * E.a4 + (r) * (r) * E.a2 + (r) * (r) * (r) - (t) * E.a3 - (t) * (t) - (r) * (t) * E.a1

/-- **s may be shifted by p σ.** -/
theorem shift_s (E : WCurve) (p r s t σ : Int) (h : Low E p r s t) : Low E p r (s + p * σ) t := by
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩, ⟨c4, e4⟩, ⟨c6, e6⟩⟩ := h
  refine ⟨⟨c1 + 2 * σ, ?_⟩, ⟨c2 - σ * c1 - σ * σ, ?_⟩, ⟨c3, e3⟩, ⟨c4 - σ * c3, ?_⟩, ⟨c6, e6⟩⟩
  · exact comb 0 0 e1 e1 e1 (by lib_int)
  · exact comb (-(p * σ)) 0 e2 e1 e1 (by lib_int)
  · exact comb (-(p * σ)) 0 e4 e3 e3 (by lib_int)

/-- **t may be shifted by p^3 τ.** -/
theorem shift_t (E : WCurve) (p r s t τ : Int) (h : Low E p r s t) : Low E p r s (t + p * p * p * τ) := by
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩, ⟨c4, e4⟩, ⟨c6, e6⟩⟩ := h
  refine ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3 + 2 * τ, ?_⟩, ⟨c4 - τ * c1, ?_⟩, ⟨c6 - τ * c3 - τ * τ, ?_⟩⟩
  · exact comb 0 0 e3 e3 e3 (by lib_int)
  · exact comb (-(p * p * p * τ)) 0 e4 e1 e1 (by lib_int)
  · exact comb (-(p * p * p * τ)) 0 e6 e3 e3 (by lib_int)

/-- **r may be shifted by p^2 ρ, with t shifted by p^2 ρ s.** -/
theorem shift_r (E : WCurve) (p r s t ρ : Int) (h : Low E p r s t) :
    Low E p (r + p * p * ρ) s (t + p * p * ρ * s) := by
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩, ⟨c4, e4⟩, ⟨c6, e6⟩⟩ := h
  refine ⟨⟨c1, e1⟩, ⟨c2 + 3 * ρ, ?_⟩, ⟨c3 + ρ * c1, ?_⟩, ⟨c4 + 2 * ρ * c2 + 3 * ρ * ρ, ?_⟩,
    ⟨c6 + ρ * c4 + ρ * ρ * c2 + ρ * ρ * ρ, ?_⟩⟩
  · exact comb 0 0 e2 e2 e2 (by lib_int)
  · exact comb (p * p * ρ) 0 e3 e1 e1 (by lib_int)
  · exact comb (2 * (p * p * ρ)) 0 e4 e2 e2 (by lib_int)
  · exact comb (p * p * ρ) (p * p * ρ * (p * p * ρ)) e6 e4 e2 (by lib_int)

end LowerShift

#print axioms LowerShift.comb
#print axioms LowerShift.Low
#print axioms LowerShift.shift_s
#print axioms LowerShift.shift_t
#print axioms LowerShift.shift_r
