import hodge.SplitUpTo563
import hodge.SplitOneN569
import hodge.SplitOneN571
import hodge.SplitOneN577
import hodge.SplitOneN587
import hodge.SplitOneN593
import hodge.SplitOneN599
import hodge.SplitOneN601
import hodge.SplitOneN607

/-
  hodge/SplitUpTo607.lean — T41 (goals G529b, G526b up to 607): the statement of hodge/SplitUpTo563 extended
  to every odd prime p ≤ 607, from the negacyclic certificates hodge/SplitOneN<p> for p = 569, 571, 577, 587, 593, 599, 601, 607.
    PL10, new607, upto607
  Lean 4 core.
-/

namespace SplitUpTo607
open SplitUpTo227

/-- the primes 569 ≤ p ≤ 607 -/
def PL10 : List Nat := [569, 571, 577, 587, 593, 599, 601, 607]

theorem new607 (p : Nat) (hp : p ∈ PL10) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN569.split569
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN571.split571
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN577.split577
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN587.split587
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN593.split593
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN599.split599
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN601.split601
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN607.split607
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 607: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto607 (p : Nat)
    (hp : ((((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ SplitUpTo563.PL9) ∨ p ∈ PL10) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo563.upto563 p h
  | Or.inr h => new607 p h

end SplitUpTo607

#print axioms SplitUpTo607.new607
#print axioms SplitUpTo607.upto607
