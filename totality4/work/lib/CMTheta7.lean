/-
  lib/CMTheta7.lean — T46 shared library (G2259, for agent1 T48/T50 (Hecke character → GL2 CM form)): the theta series
  of the Hecke character of ℚ(√−7) is a Hecke eigenform with the eigenvalues of 49a (coefficients n ≤ 60).
  ψ(α) = α for α ≡ a nonzero square (mod √−7) (lib/CMSign7);  2c(n) = tc n = Σ_{N α = n, α normalized} tr α
  (α = u + vω, ω = (1 + √−7)/2, box |u|, |v| ≤ 12 suffices for n ≤ 60).
    tc_prime   tc p = 2aₚ(49a) for the primes p < 60 (aₚ by point counting, lib/CMCurves)
    tc_mult    2 tc(mn) = tc m · tc n for coprime m, n ≥ 2 with mn ≤ 60
    tc_sq      2 tc(p²) = tc(p)² − 4p for p = 2, 3, 5 and tc(49) = tc(7) = 0
  Lean 4 core only, decided, no axioms.
-/
import lib.CMSignAll

namespace LibCMTheta7
open LibCMCurves LibCMSignAll LibQuat11Points

def box12 : List (Int × Int) :=
  (rangeN 25).foldr (fun (i : Nat) acc => (rangeN 25).map (fun (j : Nat) => ((i : Int) - 12, (j : Int) - 12)) ++ acc) []

def tc (n : Nat) : Int :=
  ((box12.filter (fun π => decide (π.1 * π.1 + π.1 * π.2 + 2 * π.2 * π.2 = (n : Int)) && sqB 7 (π.1 + 4 * π.2))).map
    (fun π => 2 * π.1 + π.2)).foldr (· + ·) 0

def primes60 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- **the theta coefficients at primes are the traces of 49a** -/
theorem tc_prime : primes60.all (fun p => decide (tc p = 2 * apW c7 p)) = true := by decide +kernel

def pairs60 : List (Nat × Nat) :=
  (rangeN 61).foldr (fun m acc => ((rangeN 61).filter (fun n => decide (2 ≤ m) && decide (m < n) && decide (m * n ≤ 60) &&
    decide (Nat.gcd m n = 1))).map (fun n => (m, n)) ++ acc) []

/-- **multiplicativity** of the theta coefficients on coprime pairs with product ≤ 60 -/
theorem tc_mult : pairs60.all (fun mn => decide (2 * tc (mn.1 * mn.2) = tc mn.1 * tc mn.2)) = true := by decide +kernel

/-- **Hecke relation at prime squares** -/
theorem tc_sq : 2 * tc 4 = tc 2 * tc 2 - 8 ∧ 2 * tc 9 = tc 3 * tc 3 - 12 ∧ 2 * tc 25 = tc 5 * tc 5 - 20 ∧
    tc 49 = 0 ∧ tc 7 = 0 := by decide +kernel

end LibCMTheta7

#print axioms LibCMTheta7.tc_prime
#print axioms LibCMTheta7.tc_mult
#print axioms LibCMTheta7.tc_sq
