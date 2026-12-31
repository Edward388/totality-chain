/-
  lib/CMSignAll.lean — T46 shared library (G2257, for agent1 T48 (Hecke characters of the class-number-one fields)):
  the sign rule of lib/CMSign7 for all six CM curves of lib/CMCurves, d = 7, 11, 19, 43, 67, 163 (d ≡ 3 mod 4).
  With ω = (1 + √−d)/2 (ω² = ω − (1+d)/4), π = u + vω has norm u² + uv + ((1+d)/4)v² and trace 2u + v; modulo √−d,
  ω ≡ h = (d + 1)/2 (= 1/2 mod d), so π ≡ u + hv.  Rule: aₚ = π + π̄ for the generator π of norm p with
  π ≡ a nonzero square (mod √−d)  (−1 is a non-square mod d, so exactly one of ±π qualifies).
    signB d c p    some π of norm p in the box |u|, |v| ≤ 20 satisfies the rule, and every such π has trace aₚ
    sign_all       signB for every split prime p < 100 (p ≠ d) of each of the six curves
  Lean 4 core only, decided, no axioms.
-/
import lib.CMCurves

namespace LibCMSignAll
open LibCMCurves LibQuat11Points

def box : List (Int × Int) :=
  (rangeN 41).foldr (fun (i : Nat) acc => (rangeN 41).map (fun (j : Nat) => ((i : Int) - 20, (j : Int) - 20)) ++ acc) []

/-- r is a nonzero square mod d -/
def sqB (d : Nat) (r : Int) : Bool := (rangeN d).any (fun (x : Nat) => !(decide (x = 0)) && decide (((x : Int) * x - r) % (d : Int) = 0))

def goodB (d p : Nat) (π : Int × Int) : Bool :=
  decide (π.1 * π.1 + π.1 * π.2 + (((1 + d) / 4 : Nat) : Int) * π.2 * π.2 = (p : Int)) &&
    sqB d (π.1 + (((d + 1) / 2 : Nat) : Int) * π.2)

def signB (d : Nat) (c : W) (p : Nat) : Bool :=
  box.any (goodB d p) && box.all (fun π => !(goodB d p π) || decide (2 * π.1 + π.2 = apW c p))

def primes100 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- the rule at every split prime p < 100, p ≠ d -/
def allSign (d : Nat) (c : W) : Bool :=
  (primes100.filter (fun p => !(decide (p = d)) && splitB d p)).all (fun p => signB d c p)

theorem s7 : allSign 7 c7 = true := by decide +kernel
theorem s11 : allSign 11 c11 = true := by decide +kernel
theorem s19 : allSign 19 c19 = true := by decide +kernel
theorem s43 : allSign 43 c43 = true := by decide +kernel
theorem s67 : allSign 67 c67 = true := by decide +kernel
theorem s163 : allSign 163 c163 = true := by decide +kernel

/-- **aₚ = trace of the generator π ≡ □ (mod √−d)** for the six class-number-one CM curves, split p < 100. -/
theorem sign_all : allSign 7 c7 = true ∧ allSign 11 c11 = true ∧ allSign 19 c19 = true ∧ allSign 43 c43 = true ∧
    allSign 67 c67 = true ∧ allSign 163 c163 = true := ⟨s7, s11, s19, s43, s67, s163⟩

end LibCMSignAll

#print axioms LibCMSignAll.sign_all

#print axioms LibCMSignAll.s7
#print axioms LibCMSignAll.s11
#print axioms LibCMSignAll.s19
#print axioms LibCMSignAll.s43
#print axioms LibCMSignAll.s67
#print axioms LibCMSignAll.s163
