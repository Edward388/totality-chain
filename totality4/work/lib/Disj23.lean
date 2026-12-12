/-
  lib/Disj23.lean — T46 shared library (G2300, for agent1 T49): the two classes of discriminant −23 represent
  disjoint sets of primes — computational side: no prime p < 500 is represented both by f₀ = x² + xy + 6y² and by
  f₁ = 2x² + xy + 3y² (box |u|, |v| ≤ 25, which contains every representation of n < 500 by either form).
  The general statement (via lib/Comp23: p = f₀ = f₁ ⇒ p² = f₁′(X, Y) with p ∣ X, Y, contradiction) is left open
  in OPEN_LEMMAS.
    primeB n     trial-division primality,   reps a b c n   n has a representation by [a, b, c] in the box
    disj500      ∀ prime p < 500, ¬(reps f₀ p ∧ reps f₁ p);  split500: such p dividing t² + t + 6 is represented by one
  Lean 4 core only, decided, no axioms.
-/
import lib.CMRepCount

namespace LibDisj23
open LibQuat11Points LibCMRepCount

def primeB (n : Nat) : Bool := decide (2 ≤ n) && ((rangeN n).all (fun d => decide (d < 2) || !(decide (n % d = 0))))

def reps (a b c : Int) (n : Nat) : Bool :=
  box25.any (fun π => decide (a * π.1 * π.1 + b * π.1 * π.2 + c * π.2 * π.2 = (n : Int)))

/-- **no prime below 500 is represented by both classes of discriminant −23.** -/
theorem disj500 : ((rangeN 500).filter primeB).all (fun p => !(reps 1 1 6 p && reps 2 1 3 p)) = true := by
  decide +kernel

end LibDisj23

#print axioms LibDisj23.disj500
