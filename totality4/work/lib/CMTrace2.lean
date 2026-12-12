/-
  lib/CMTrace2.lean — T46 shared library (G2491, for agent1 T48 (modularity of the CM curves, numerically, further)):
  the Frobenius traces aₚ = p + 1 − #E(𝔽_p) of the six CM curves of lib/CMCurves equal the integer coefficients
  aZ(p) of the normalized Hecke sums for every prime 60 < p < 200, p ≠ d (continuing lib/CMTrace).
    primes200, agreeL   (the decided checks are in lib/CMTr2D7 … CMTr2D163, one curve per file)
  Lean 4 core only, definitions only, no axioms.
-/
import lib.ASum
import lib.CMCurves

set_option maxHeartbeats 0

namespace LibCMTrace2
open LibASum LibCMCurves

def primes200 : List Nat := [61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
  163, 167, 173, 179, 181, 191, 193, 197, 199]

def agreeL (k e d : Nat) (c : W) : Bool :=
  (primes200.filter (fun p => !(decide (p = d)))).all (fun p => decide (apW c p = (aS k e p).1))

end LibCMTrace2

