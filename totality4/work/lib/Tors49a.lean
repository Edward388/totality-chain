/-
  lib/Tors49a.lean — T46 shared library (G2278, for agent2 BSD and agent1 T48): the rational 2-torsion of the CM curve
  49a, y² + xy = x³ − x² − 2x − 1 (a₁ = 1, a₂ = −1, a₃ = 0, a₄ = −2, a₆ = −1).
    P_on        P = (2, −1) ∈ E
    P_two       η(P) = 2y + a₁x + a₃ = 0, so P = −P (lib/WeierDom.two_tors): P has order 2
    P_quartic   then 4x³ + b₂x² + 2b₄x + b₆ = 0 at x = 2 (lib/WeierDom.two_tors_quartic)
    even_counts #E(𝔽_p) = p + 1 − aₚ is even for all good primes p < 60 (aₚ from lib/CMCurves), as the 2-torsion
                point reduces to a point of order 2 mod p
  Lean 4 core only, decided, no axioms.
-/
import lib.WeierDom
import lib.CMCurves

namespace LibTors49a
open DetChain LibRing LibInt LibWeierChord LibWeierDom LibWeierSquare LibCMCurves

theorem P_on : onW intR 1 (-1) 0 (-2) (-1) 2 (-1) := by decide

theorem P_two : (-1 : Int) = ny intR 1 0 2 (-1) := by decide

theorem P_eta : eta intR 1 0 2 (-1) = intR.zero :=
  (two_tors intR 1 0 2 (-1)).1 P_two

theorem P_quartic : quartic intR 1 (-1) 0 (-2) (-1) 2 = intR.zero :=
  two_tors_quartic intR 1 (-1) 0 (-2) (-1) 2 (-1) P_on P_two

/-- **#E(𝔽_p) is even** for the good primes p < 60 of 49a. -/
theorem even_counts : (primes60.filter (fun p => !(decide (p = 7)))).all (fun p => decide (ptsW c7 p % 2 = 0)) = true := by
  decide +kernel

end LibTors49a

#print axioms LibTors49a.P_on
#print axioms LibTors49a.P_two
#print axioms LibTors49a.P_eta
#print axioms LibTors49a.P_quartic
#print axioms LibTors49a.even_counts
