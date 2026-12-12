/-
  lib/CMTorsGcd.lean — T46 shared library (G2280, for agent2 BSD and agent1 T48): the computational side of the
  rational torsion of the CM curves of lib/CMCurves, lib/CMCurve2: the gcd of #E(𝔽_p) over good primes p < 45.
  (E(ℚ)_tors injects into E(𝔽_p) for good p > 2 — the formal-group step, not proved here — so the torsion order
  divides this gcd.)
    gcd = 1 for 121b, 361a, 1849a, 4489a, 26569a (trivial torsion), gcd = 2 for 49a (lib/Tors49a: (2, −1)) and for
    y² = x³ + 4x² + 2x ((0, 0), η = 2y = 0)
  Lean 4 core only, decided, no axioms.
-/
import lib.CMCurve2

namespace LibCMTorsGcd
open LibCMCurves LibCMCurve2

def odd45 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def gcdPts (d : Nat) (c : W) : Nat := ((odd45.filter (fun p => !(decide (p = d)))).map (ptsW c)).foldr Nat.gcd 0

/-- **gcd of the point counts** over the good odd primes p < 45. -/
theorem gcds : gcdPts 7 c7 = 2 ∧ gcdPts 11 c11 = 1 ∧ gcdPts 19 c19 = 1 ∧ gcdPts 43 c43 = 1 ∧ gcdPts 67 c67 = 1 ∧
    gcdPts 163 c163 = 1 ∧ gcdPts 2 c8 = 2 := by decide +kernel

/-- (0, 0) is a 2-torsion point of y² = x³ + 4x² + 2x -/
theorem zero_on : ptsW c8 3 = 6 ∧ onB c8 3 0 0 = true := by decide

end LibCMTorsGcd

#print axioms LibCMTorsGcd.gcds
#print axioms LibCMTorsGcd.zero_on
