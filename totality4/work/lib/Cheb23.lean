/-
  lib/Cheb23.lean — T46 shared library (G2293, G2295, for agent1 T49): the size side of lib/Cubic23.
    cheb200     among the 45 primes p < 200, p ≠ 23, x³ − x − 1 has 3 roots mod p for 4 primes (Frobenius = 1),
                one root for 24 (transpositions), no root for 17 (3-cycles) — the exact Chebotarev table
                (densities 1/6, 1/2, 1/3)
    sqRel       a_{p²} = a_p² − (p/23) for p ≤ 29, p ≠ 23, with a_n = (r₀(n) − r₁(n))/2 counted in the box |u|, |v| ≤ 30
                (the weight-one Hecke relation, χ = χ₋₂₃)
  Lean 4 core only, decided, no axioms.
-/
import lib.Cubic23

namespace LibCheb23
open LibQuat11Points LibCubic23 LibCMRepCount

def cnt (k : Int) : Nat := (primes200.filter (fun p => decide (nroots p = k))).length

/-- **Chebotarev table** for the splitting field of x³ − x − 1, primes p < 200. -/
theorem cheb200 : primes200.length = 45 ∧ cnt 3 = 4 ∧ cnt 1 = 24 ∧ cnt 0 = 17 := by decide +kernel

def box30 : List (Int × Int) :=
  (rangeN 61).foldr (fun (i : Nat) acc => (rangeN 61).map (fun (j : Nat) => ((i : Int) - 30, (j : Int) - 30)) ++ acc) []

def r30 (a b c : Int) (n : Nat) : Int :=
  ((box30.filter (fun π => decide (a * π.1 * π.1 + b * π.1 * π.2 + c * π.2 * π.2 = (n : Int)))).length : Nat)

def okSq (p : Nat) : Bool :=
  let ap := rq 1 1 6 p - rq 2 1 3 p
  decide (r30 1 1 6 (p * p) - r30 2 1 3 (p * p) = ap * ap / 2 - 2 * chiL 23 p)

/-- **a_{p²} = a_p² − χ₋₂₃(p)** for p ≤ 29, p ≠ 23 (stated as 2a_{p²} = (2a_p)²/2 − 2χ). -/
theorem sqRel : [2, 3, 5, 7, 11, 13, 17, 19, 29].all okSq = true := by decide +kernel

end LibCheb23

#print axioms LibCheb23.cheb200
#print axioms LibCheb23.sqRel
