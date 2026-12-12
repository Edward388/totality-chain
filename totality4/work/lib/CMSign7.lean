/-
  lib/CMSign7.lean — T46 shared library (G2253, for agent1 T48 (Hecke character of ℚ(√−7))): the sign of aₚ for the
  CM curve 49a.  With ω = (1 + √−7)/2 (ω² = ω − 2), π = u + vω has norm u² + uv + 2v² and trace 2u + v; modulo √−7,
  ω ≡ 4 (2·4 ≡ 1 mod 7), so π ≡ u + 4v.  Normalization: π ≡ a nonzero square (1, 2, 4) mod √−7 (exactly one of ±π).
    signB p     some π of norm p in the box |u|, |v| ≤ 20 has u + 4v ≡ 1, 2, 4 (mod 7), and every such π has
                trace 2u + v = aₚ(49a)
    sign_all    signB p for every prime p < 100 that splits in ℚ(√−7) (p = 2, 11, 23, 29, 37, 43, 53, 67, 71, 79):
                aₚ(49a) = π + π̄ for the normalized generator π of norm p (the Hecke character value)
  Lean 4 core only, decided, no axioms.
-/
import lib.CMCurves

namespace LibCMSign7
open LibCMCurves

def box : List (Int × Int) :=
  (LibQuat11Points.rangeN 41).foldr (fun (i : Nat) acc =>
    (LibQuat11Points.rangeN 41).map (fun (j : Nat) => ((i : Int) - 20, (j : Int) - 20)) ++ acc) []

def goodB (p : Nat) (π : Int × Int) : Bool :=
  decide (π.1 * π.1 + π.1 * π.2 + 2 * π.2 * π.2 = (p : Int)) &&
    (decide ((π.1 + 4 * π.2) % 7 = 1) || decide ((π.1 + 4 * π.2) % 7 = 2) || decide ((π.1 + 4 * π.2) % 7 = 4))

def signB (p : Nat) : Bool :=
  box.any (goodB p) && box.all (fun π => !(goodB p π) || decide (2 * π.1 + π.2 = apW c7 p))

/-- **aₚ(49a) = trace of the normalized generator of norm p** for the split primes p < 100. -/
theorem sign_all : [2, 11, 23, 29, 37, 43, 53, 67, 71, 79].all signB = true := by decide +kernel

end LibCMSign7

#print axioms LibCMSign7.sign_all
