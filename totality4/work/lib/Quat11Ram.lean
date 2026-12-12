/-
  lib/Quat11Ram.lean — T46 shared library (G2229, for agent1 T51/G4 and agent2 BSD (11a)): the Ramanujan–Petersson
  (Deligne) bound for the first coefficients of the level-11 newform, in squared integer form.
    dcnt n         number of divisors of n
    ram10          aₙ² ≤ d(n)² · n  for n = 1 … 10   (|aₙ| ≤ d(n) √n)
    ram_prime      aₚ² ≤ 4p for p = 2, 3, 5, 7  (the n = p case, d(p) = 2)
  Lean 4 core only, decided, no axioms.
-/
import lib.Quat11Cong5

namespace LibQuat11Ram
open LibQuat11Cong5 LibQuat11Points

def dcnt (n : Nat) : Nat := ((rangeN (n + 1)).filter (fun d => !(Nat.beq d 0) && Nat.beq (n % d) 0)).length

def ramOK (n : Nat) : Bool := decide (an n * an n ≤ ((dcnt n * dcnt n * n : Nat) : Int))

/-- **|aₙ| ≤ d(n)√n** for n = 1 … 10. -/
theorem ram10 : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map ramOK = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun _ => true) := by
  decide

/-- **|aₚ| ≤ 2√p** for p = 2, 3, 5, 7, read off the newform list. -/
theorem ram_prime : an 2 * an 2 ≤ 8 ∧ an 3 * an 3 ≤ 12 ∧ an 5 * an 5 ≤ 20 ∧ an 7 * an 7 ≤ 28 := by decide

end LibQuat11Ram

#print axioms LibQuat11Ram.ram10
#print axioms LibQuat11Ram.ram_prime
