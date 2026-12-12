import hodge.SplitUpTo607
import hodge.SplitOneN613
import hodge.SplitOneN617
import hodge.SplitOneN619
import hodge.SplitOneN631
import hodge.SplitOneN641
import hodge.SplitOneN643
import hodge.SplitOneN647
import hodge.SplitOneN653

/-
  hodge/SplitUpTo653.lean — T41 (goals G529b, G526b up to 653): the statement of hodge/SplitUpTo607 extended
  to every odd prime p ≤ 653, from the negacyclic certificates hodge/SplitOneN<p> for p = 613, 617, 619, 631, 641, 643, 647, 653.
    PL11, new653, upto653
  Lean 4 core.
-/

namespace SplitUpTo653
open SplitUpTo227

/-- the primes 613 ≤ p ≤ 653 -/
def PL11 : List Nat := [613, 617, 619, 631, 641, 643, 647, 653]

theorem new653 (p : Nat) (hp : p ∈ PL11) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN613.split613
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN617.split617
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN619.split619
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN631.split631
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN641.split641
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN643.split643
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN647.split647
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN653.split653
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 653: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto653 (p : Nat)
    (hp : (((((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ SplitUpTo563.PL9) ∨ p ∈ SplitUpTo607.PL10) ∨ p ∈ PL11) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo607.upto607 p h
  | Or.inr h => new653 p h

end SplitUpTo653

#print axioms SplitUpTo653.new653
#print axioms SplitUpTo653.upto653
