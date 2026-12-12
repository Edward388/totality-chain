/-
  lib/CMTrace.lean — T46 shared library (G2472, for agent1 T48 (modularity of the CM curves, numerically)):
  the Frobenius traces aₚ = p + 1 − #E(𝔽_p) of the six CM curves of lib/CMCurves equal the integer coefficients
  aZ(p) of the normalized Hecke sums of lib/ARat (a(p) = π + π̄ with π normalized), for every prime p < 60, p ≠ d.
    agreeB, trace7 … trace163   decided
  Lean 4 core only, decided computations (Kamiak), no axioms.
-/
import lib.ASum
import lib.CMCurves

set_option maxHeartbeats 0

namespace LibCMTrace
open LibASum LibCMCurves

def agreeB (k e d : Nat) (c : W) : Bool :=
  (primes60.filter (fun p => !(decide (p = d)))).all (fun p => decide (apW c p = (aS k e p).1))

theorem trace7 : agreeB 0 6 7 c7 = true := by decide +kernel
theorem trace11 : agreeB 1 10 11 c11 = true := by decide +kernel
theorem trace19 : agreeB 3 18 19 c19 = true := by decide +kernel
theorem trace43 : agreeB 9 42 43 c43 = true := by decide +kernel
theorem trace67 : agreeB 15 66 67 c67 = true := by decide +kernel
theorem trace163 : agreeB 39 162 163 c163 = true := by decide +kernel

end LibCMTrace

#print axioms LibCMTrace.trace7
#print axioms LibCMTrace.trace11
#print axioms LibCMTrace.trace19
#print axioms LibCMTrace.trace43
#print axioms LibCMTrace.trace67
#print axioms LibCMTrace.trace163
