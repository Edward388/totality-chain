/-
  lib/Cubic23.lean — T46 shared library (G2287, for agent1 T49 (Artin S₃ representation of conductor 23) and agent3 T45):
  the Galois side of the level-23 weight-one form.  For primes p ≠ 23, p < 200,
      #{x mod p : x³ − x − 1 ≡ 0} = 1 + (r₀(p) − r₁(p))/2,
  where r₀, r₁ count representations by x² + xy + 6y² and 2x² + xy + 3y² (lib/D23: (r₀ − r₁)/2 = a_p of η(z)η(23z)).
  So a_p = 2 (x³ − x − 1 splits completely), 0 (one root), −1 (irreducible) — the trace of Frobenius in the
  2-dimensional representation of S₃ = Gal(splitting field / ℚ).
    nroots p      roots of x³ − x − 1 in ℤ/p,   r0 p, r1 p   representation counts in the box |u|, |v| ≤ 20
    artin23       the identity for all primes p < 200, p ≠ 23
    artin31, artin59   the same for x³ + x + 1 (disc −31; forms [1,1,8], [2,1,4]) and x³ + 2x + 1 (disc −59; [1,1,15], [3,1,5])
  Lean 4 core only, decided, no axioms.
-/
import lib.CMRecip

namespace LibCubic23
open LibQuat11Points LibCMRecip LibCMRepCount

def box20 : List (Int × Int) :=
  (rangeN 41).foldr (fun (i : Nat) acc => (rangeN 41).map (fun (j : Nat) => ((i : Int) - 20, (j : Int) - 20)) ++ acc) []

def rq (a b c : Int) (n : Nat) : Int :=
  ((box20.filter (fun π => decide (a * π.1 * π.1 + b * π.1 * π.2 + c * π.2 * π.2 = (n : Int)))).length : Nat)

def nroots (p : Nat) : Int :=
  (((rangeN p).filter (fun (x : Nat) => decide ((((x : Int) * x * x - x - 1) % (p : Int)) = 0))).length : Nat)

def primes200 : List Nat := 2 :: (LibCMRecip.oddPrimes200.filter (fun p => !(decide (p = 23))))

def okP (p : Nat) : Bool := decide (2 * (nroots p - 1) = rq 1 1 6 p - rq 2 1 3 p)

/-- **#roots of x³ − x − 1 mod p = 1 + a_p(η(z)η(23z))** for primes p < 200, p ≠ 23. -/
theorem artin23 : primes200.all okP = true := by decide +kernel

def nrootsC (c1 c0 : Int) (p : Nat) : Int :=
  (((rangeN p).filter (fun (x : Nat) => decide ((((x : Int) * x * x + c1 * x + c0) % (p : Int)) = 0))).length : Nat)

def okC (c1 c0 b0 b1 b2 : Int) (p : Nat) : Bool := decide (2 * (nrootsC c1 c0 p - 1) = rq 1 1 b0 p - rq b1 1 b2 p)

def primesNot (d : Nat) : List Nat := 2 :: (LibCMRecip.oddPrimes200.filter (fun p => !(decide (p = d))))

/-- **discriminant −31**: x³ + x + 1 against x² + xy + 8y², 2x² + xy + 4y² (p < 200, p ≠ 31). -/
theorem artin31 : (primesNot 31).all (okC 1 1 8 2 4) = true := by decide +kernel

/-- **discriminant −59**: x³ + 2x + 1 against x² + xy + 15y², 3x² + xy + 5y² (p < 200, p ≠ 59). -/
theorem artin59 : (primesNot 59).all (okC 2 1 15 3 5) = true := by decide +kernel

end LibCubic23

#print axioms LibCubic23.artin23
#print axioms LibCubic23.artin31
#print axioms LibCubic23.artin59
