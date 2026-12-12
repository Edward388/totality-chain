/-
  lib/CMCurve2.lean — T46 shared library (G2252, for agent1 T48): the CM curve of ℚ(√−2) (discriminant −8),
  E : y² = x³ + 4x² + 2x (conductor 256), with the CM pattern at all odd primes p < 100:
    −2 not a square mod p (p ≡ 5, 7 mod 8)  ⇒  aₚ = 0;    −2 a square (p ≡ 1, 3 mod 8)  ⇒  aₚ² + 8b² = 4p  (p = (aₚ/2)² + 2b²)
  using the counting tools of lib/CMCurves (ptsW, apW, cmB with d = 8: x² + 8 ≡ 0 ⇔ x'² + 2 ≡ 0 for odd p).
  Lean 4 core only, decided, no axioms.
-/
import lib.CMCurves

namespace LibCMCurve2
open LibCMCurves

def c8 : W := ⟨0, 4, 0, 2, 0⟩

def odd100 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- **CM pattern of y² = x³ + 4x² + 2x** at all odd primes p < 100. -/
theorem cm8 : odd100.all (fun p => cmB 8 c8 p) = true := by decide +kernel

/-- two sample traces: a₃ = −2 (3 = 1 + 2·1), a₁₁ = −6 (11 = 3² + 2·1), a₅ = a₇ = 0 -/
theorem samples : apW c8 3 = -2 ∧ apW c8 5 = 0 ∧ apW c8 7 = 0 ∧ apW c8 11 = -6 := by decide +kernel

end LibCMCurve2

#print axioms LibCMCurve2.cm8
#print axioms LibCMCurve2.samples
