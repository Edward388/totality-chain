import hodge.SplitUpTo499
import hodge.SplitOneN503
import hodge.SplitOneN509
import hodge.SplitOneN521
import hodge.SplitOneN523
import hodge.SplitOneN541
import hodge.SplitOneN547
import hodge.SplitOneN557
import hodge.SplitOneN563

/-
  hodge/SplitUpTo563.lean — T41 (goals G529b, G526b up to 563): the statement of hodge/SplitUpTo499 extended
  to every odd prime p ≤ 563, from the negacyclic certificates hodge/SplitOneN<p> for p = 503, 509, 521, 523, 541, 547, 557, 563.
    PL9, new563, upto563
  Lean 4 core.
-/

namespace SplitUpTo563
open SplitUpTo227

/-- the primes 503 ≤ p ≤ 563 -/
def PL9 : List Nat := [503, 509, 521, 523, 541, 547, 557, 563]

theorem new563 (p : Nat) (hp : p ∈ PL9) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN503.split503
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN509.split509
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN521.split521
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN523.split523
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN541.split541
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN547.split547
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN557.split557
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN563.split563
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 563: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto563 (p : Nat)
    (hp : (((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ PL9) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo499.upto499 p h
  | Or.inr h => new563 p h

end SplitUpTo563

#print axioms SplitUpTo563.new563
#print axioms SplitUpTo563.upto563
