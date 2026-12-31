/-
  lib/CMThetaAll.lean — T46 shared library (G2262, for agent1 T48/T50 (Hecke character → GL2 CM form)): lib/CMTheta7
  for all six class-number-one fields ℚ(√−d), d = 7, 11, 19, 43, 67, 163.
  ψ(α) = α for α ≡ a nonzero square (mod √−d);  tcD d n = Σ_{N α = n, α normalized} tr α  (= 2c(n)),
  α = u + vω, ω = (1 + √−d)/2, N α = u² + uv + ((1+d)/4)v², α ≡ u + ((d+1)/2)v (mod √−d), box |u|, |v| ≤ 12 (n ≤ 60).
    thetaOK d c   tcD d p = 2aₚ (primes p < 60, p ≠ d), 2 tcD(mn) = tcD m · tcD n (coprime, mn ≤ 60),
                  2 tcD(p²) = tcD(p)² − 4p (p = 2, 3, 5, 7, p ≠ d)
    theta_all     thetaOK for the six curves of lib/CMCurves: each CM theta series is a Hecke eigenform with the
                  Frobenius traces of its curve as eigenvalues (first 60 coefficients)
  Lean 4 core only, decided, no axioms.
-/
import lib.CMTheta7

namespace LibCMThetaAll
open LibCMCurves LibCMSignAll LibCMTheta7 LibQuat11Points

def tcD (d n : Nat) : Int :=
  ((box12.filter (fun π => decide (π.1 * π.1 + π.1 * π.2 + (((1 + d) / 4 : Nat) : Int) * π.2 * π.2 = (n : Int)) &&
    sqB d (π.1 + (((d + 1) / 2 : Nat) : Int) * π.2))).map (fun π => 2 * π.1 + π.2)).foldr (· + ·) 0

def thetaOK (d : Nat) (c : W) : Bool :=
  (LibCMTheta7.primes60.filter (fun p => !(decide (p = d)))).all (fun p => decide (tcD d p = 2 * apW c p)) &&
  pairs60.all (fun mn => decide (2 * tcD d (mn.1 * mn.2) = tcD d mn.1 * tcD d mn.2)) &&
  ([2, 3, 5, 7].filter (fun p => !(decide (p = d)))).all
    (fun p => decide (2 * tcD d (p * p) = tcD d p * tcD d p - 4 * (p : Int)))

theorem t7 : thetaOK 7 c7 = true := by decide +kernel
theorem t11 : thetaOK 11 c11 = true := by decide +kernel
theorem t19 : thetaOK 19 c19 = true := by decide +kernel
theorem t43 : thetaOK 43 c43 = true := by decide +kernel
theorem t67 : thetaOK 67 c67 = true := by decide +kernel
theorem t163 : thetaOK 163 c163 = true := by decide +kernel

/-- **The six CM theta series are Hecke eigenforms with the traces of their curves** (n ≤ 60). -/
theorem theta_all : thetaOK 7 c7 = true ∧ thetaOK 11 c11 = true ∧ thetaOK 19 c19 = true ∧ thetaOK 43 c43 = true ∧
    thetaOK 67 c67 = true ∧ thetaOK 163 c163 = true := ⟨t7, t11, t19, t43, t67, t163⟩

end LibCMThetaAll

#print axioms LibCMThetaAll.theta_all

#print axioms LibCMThetaAll.t7
#print axioms LibCMThetaAll.t11
#print axioms LibCMThetaAll.t19
#print axioms LibCMThetaAll.t43
#print axioms LibCMThetaAll.t67
#print axioms LibCMThetaAll.t163
