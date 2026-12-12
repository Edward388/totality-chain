/-
  lang/H2Bound11 — T51 / G4 (b2), (E1b uniform) row 2: **box bound for the form h2 = Hi(2, θ, 2) on O²**:
  h2(v) = m ⇒ |vᵢ| ≤ 120 m, from sum-of-squares certificates D·h2 = Σ c_j L_j² + c·vᵢ²
  (data/t51/h2bound_gen.py, an LDL with vᵢ last), as lang/Iso11T2q does for qA.
  Lean 4 core only, proofs by hand (lib_int, GaussEuclid.nas), no axioms.
-/
import lang.H2Bnd11a
import lang.H2Bnd11b
import lang.H2Bnd11c
import lang.H2Bnd11d

namespace H2Bound11

/-- **h2(v) = m ⇒ v ∈ box 120 m.** -/
theorem h2_inB (m : Nat) (x : BijCount.P4) (h : IdealCnt11b.h2 x = Int.ofNat m) : BijCount.inB (120 * m) x :=
  ⟨bound_1 x.1.1 x.1.2 x.2.1 x.2.2 m h, bound_2 x.1.1 x.1.2 x.2.1 x.2.2 m h,
   bound_3 x.1.1 x.1.2 x.2.1 x.2.2 m h, bound_4 x.1.1 x.1.2 x.2.1 x.2.2 m h⟩

end H2Bound11

#print axioms H2Bound11.h2_inB
