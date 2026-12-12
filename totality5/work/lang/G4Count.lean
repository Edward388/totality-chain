/-
  lang/G4Count — T43, cycle 365: 5 | #E(𝔽_p) for 11a: y² + y = x³ − x², every odd prime p ≠ 11 (G4).

    g4_points   Σ_{P ∈ {O} ∪ 𝔽_p²} [P ∈ E ∪ {O}] = 5k
    g4          1 + #{(x, y) ∈ 𝔽_p² : y² + y = x³ − x²} = 5k
  The translation τ by the 5-torsion point T = (0, 0) (G4Map: τ⁵ = id; G4Fix: τ preserves E ∪ {O} and has no fixed point there
  for p ≠ 11) and the orbit count Orbit5.orbit5 on the completely listed set {O} ∪ 𝔽_p² (Pairs).
  Since #E(𝔽_p) = p + 1 − a_p, this is a_p ≡ p + 1 (mod 5) for the newform 11a.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.G4Fix

namespace G4Count

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Trans G4Map G4Fix Pairs

variable (m : Nat)

/-- **5 | #(E(𝔽_p) ∪ {O})** for 11a, p ≠ 11. -/
theorem g4_points (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h11 : eleven m ≠ (ring (2 * m + 1 + 1)).zero) : ∃ k : Int, sumK LibInt.intR (onE m) (ptsL m) = 5 * k :=
  ⟨_, Orbit5.orbit5 (ptsL m) (complete_pts m) (code m) (code_inj m) (tau m) (tau5 m hpr) (onE m) (onE_tau m hpr) (onE_fix m hpr h11)⟩

def cnt (q : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int :=
  if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul q.2 q.2) q.2 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul q.1 ((ring (2 * m + 1 + 1)).mul q.1 q.1)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul q.1 q.1)) then 1 else 0

theorem pts_split : sumK LibInt.intR (onE m) (ptsL m) = 1 + sumK LibInt.intR (cnt m) (pL m) := by
  show LibInt.intR.add 1 (sumK LibInt.intR (onE m) ((pL m).map some)) = _
  rw [sum_map]; rfl

/-- **G4: 5 | 1 + #E_aff(𝔽_p)** for y² + y = x³ − x² and every odd prime p ≠ 11. -/
theorem g4 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h11 : eleven m ≠ (ring (2 * m + 1 + 1)).zero) : ∃ k : Int, 1 + sumK LibInt.intR (cnt m) (pL m) = 5 * k := by
  rw [← pts_split]; exact g4_points m hpr h11

end G4Count

#print axioms G4Count.g4_points
#print axioms G4Count.pts_split
#print axioms G4Count.g4
