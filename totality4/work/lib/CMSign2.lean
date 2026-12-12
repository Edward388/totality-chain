/-
  lib/CMSign2.lean — T46 shared library (G2258, for agent1 T48 (Hecke character of ℚ(√−2))): the sign of aₚ for the
  CM curve y² = x³ + 4x² + 2x (lib/CMCurve2).  For an odd prime p = U² + 2v² (p ≡ 1, 3 mod 8):
      aₚ = 2U  for the representation with  U ≡ 1 or 3 (mod 8)  ↔  v ≡ 0 (mod 4)
  (found numerically for p < 400; the normalization of π = U + v√−2 modulo a power of √−2, conductor 2⁸).
    signB2 p    some (U, v) in the box |U|, |v| ≤ 20 with U² + 2v² = p obeys the rule, and every such one has 2U = aₚ
    sign2_all   for all split odd primes p < 100
  Lean 4 core only, decided, no axioms.
-/
import lib.CMCurve2
import lib.CMSignAll

namespace LibCMSign2
open LibCMCurves LibCMCurve2 LibCMSignAll

def ruleB (U v : Int) : Bool := decide (v % 4 = 0) == (decide (U % 8 = 1) || decide (U % 8 = 3))

def goodB2 (p : Nat) (π : Int × Int) : Bool := decide (π.1 * π.1 + 2 * π.2 * π.2 = (p : Int)) && ruleB π.1 π.2

def signB2 (p : Nat) : Bool := box.any (goodB2 p) && box.all (fun π => !(goodB2 p π) || decide (2 * π.1 = apW c8 p))

/-- **aₚ = 2U with U ≡ 1, 3 (mod 8) ↔ 4 ∣ v** at the split odd primes p < 100 (p = U² + 2v²). -/
theorem sign2_all : [3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97].all signB2 = true := by decide +kernel

end LibCMSign2

#print axioms LibCMSign2.sign2_all
