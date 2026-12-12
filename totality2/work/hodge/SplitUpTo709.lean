import hodge.SplitUpTo653
import hodge.SplitOneN659
import hodge.SplitOneN661
import hodge.SplitOneN673
import hodge.SplitOneN677
import hodge.SplitOneN683
import hodge.SplitOneN691
import hodge.SplitOneN701
import hodge.SplitOneN709

/-
  hodge/SplitUpTo709.lean — T41 (goals G529b, G526b up to 709): the statement of hodge/SplitUpTo653 extended
  to every odd prime p ≤ 709, from the negacyclic certificates hodge/SplitOneN<p> for p = 659, 661, 673, 677, 683, 691, 701, 709.
    PL12, new709, upto709
  Lean 4 core.
-/

namespace SplitUpTo709
open SplitUpTo227

/-- the primes 659 ≤ p ≤ 709 -/
def PL12 : List Nat := [659, 661, 673, 677, 683, 691, 701, 709]

theorem new709 (p : Nat) (hp : p ∈ PL12) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN659.split659
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN661.split661
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN673.split673
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN677.split677
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN683.split683
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN691.split691
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN701.split701
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN709.split709
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 709: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto709 (p : Nat)
    (hp : ((((((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ SplitUpTo563.PL9) ∨ p ∈ SplitUpTo607.PL10) ∨ p ∈ SplitUpTo653.PL11) ∨ p ∈ PL12) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo653.upto653 p h
  | Or.inr h => new709 p h

end SplitUpTo709

#print axioms SplitUpTo709.new709
#print axioms SplitUpTo709.upto709
