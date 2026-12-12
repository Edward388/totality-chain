/-
  lib/CMTheta2.lean — T46 shared library (G2263, for agent1 T48/T50): the Hecke character theta series of ℚ(√−2)
  for the CM curve y² = x³ + 4x² + 2x (lib/CMCurve2), with the normalization of lib/CMSign2:
  π = U + v√−2 normalized iff (U ≡ 1, 3 mod 8 ↔ 4 ∣ v);  tc2 n = Σ_{U² + 2v² = n, normalized} 2U  (odd n ≤ 60).
    tc2_prime   tc2 p = 2aₚ for the odd primes p < 60
    tc2_mult    2 tc2(mn) = tc2 m · tc2 n for odd coprime m, n ≥ 3 with mn ≤ 60
    tc2_sq      2 tc2(p²) = tc2(p)² − 4p for p = 3, 5, 7
  Lean 4 core only, decided, no axioms.
-/
import lib.CMSign2
import lib.CMTheta7

namespace LibCMTheta2
open LibCMCurves LibCMCurve2 LibCMSign2 LibCMTheta7 LibQuat11Points

def tc2 (n : Nat) : Int :=
  ((box12.filter (fun π => decide (π.1 * π.1 + 2 * π.2 * π.2 = (n : Int)) && ruleB π.1 π.2)).map
    (fun π => 2 * π.1)).foldr (· + ·) 0

def oddPrimes60 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

theorem tc2_prime : oddPrimes60.all (fun p => decide (tc2 p = 2 * apW c8 p)) = true := by decide +kernel

theorem tc2_mult : (pairs60.filter (fun mn => decide (mn.1 % 2 = 1) && decide (mn.2 % 2 = 1))).all
    (fun mn => decide (2 * tc2 (mn.1 * mn.2) = tc2 mn.1 * tc2 mn.2)) = true := by decide +kernel

theorem tc2_sq : 2 * tc2 9 = tc2 3 * tc2 3 - 12 ∧ 2 * tc2 25 = tc2 5 * tc2 5 - 20 ∧ 2 * tc2 49 = tc2 7 * tc2 7 - 28 := by
  decide +kernel

end LibCMTheta2

#print axioms LibCMTheta2.tc2_prime
#print axioms LibCMTheta2.tc2_mult
#print axioms LibCMTheta2.tc2_sq
