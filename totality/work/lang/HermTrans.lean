/-
  lang/HermTrans — T51 / G4 (b1) at all n, (sw2b′) the last step of the minimum-1 case: **completing the norm**
  for a binary Hermitian form with first coefficient 1 over O = ℤ[θ] (θ² = θ − 3, N(x + yθ) = x² + xy + 3y²):
    N α + Tr(ᾱ b β) + c N β = N(α + b β) + (c − N b) N β,
  so with c − N b = 1 the form is N(α′) + N(β) in the basis α′ = α + b β, i.e. equivalent to (1, 0, 1).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace HermTrans

/-- **N α + Tr(ᾱ b β) + c N β = N(α + b β) + (c − N b) N β** (coordinates α = a1 + a2 θ, β = e1 + e2 θ, b = b1 + b2 θ). -/
theorem complete (a1 a2 e1 e2 b1 b2 c : Int) :
    (a1) * (a1) + (a1) * (a2) + 3 * ((a2) * (a2)) + (2 * (((a1) + (a2)) * ((b1) * (e1) - 3 * ((b2) * (e2))) - 3 * ((-(a2)) * ((b1) * (e2) + (b2) * (e1) + (b2) * (e2)))) + (((a1) + (a2)) * ((b1) * (e2) + (b2) * (e1) + (b2) * (e2)) + (-(a2)) * ((b1) * (e1) - 3 * ((b2) * (e2))) + (-(a2)) * ((b1) * (e2) + (b2) * (e1) + (b2) * (e2)))) + c * ((e1) * (e1) + (e1) * (e2) + 3 * ((e2) * (e2)))
      = (((a1) + ((b1) * (e1) - 3 * ((b2) * (e2)))) * ((a1) + ((b1) * (e1) - 3 * ((b2) * (e2)))) + ((a1) + ((b1) * (e1) - 3 * ((b2) * (e2)))) * ((a2) + ((b1) * (e2) + (b2) * (e1) + (b2) * (e2))) + 3 * (((a2) + ((b1) * (e2) + (b2) * (e1) + (b2) * (e2))) * ((a2) + ((b1) * (e2) + (b2) * (e1) + (b2) * (e2))))) + (c - ((b1) * (b1) + (b1) * (b2) + 3 * ((b2) * (b2)))) * ((e1) * (e1) + (e1) * (e2) + 3 * ((e2) * (e2))) := by
  lib_int

end HermTrans

#print axioms HermTrans.complete
