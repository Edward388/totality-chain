import hodge.SplitUpTo709
import hodge.SplitOneN719
import hodge.SplitOneN727
import hodge.SplitOneN733
import hodge.SplitOneN739
import hodge.SplitOneN743
import hodge.SplitOneN751
import hodge.SplitOneN757
import hodge.SplitOneN761

/-
  hodge/SplitUpTo761.lean — T41 (goals G529b, G526b up to 761): the statement of hodge/SplitUpTo709 extended
  to every odd prime p ≤ 761, from the negacyclic certificates hodge/SplitOneN<p> for p = 719, 727, 733, 739, 743, 751, 757, 761.
    PL13, new761, upto761
  Lean 4 core.
-/

namespace SplitUpTo761
open SplitUpTo227

/-- the primes 719 ≤ p ≤ 761 -/
def PL13 : List Nat := [719, 727, 733, 739, 743, 751, 757, 761]

theorem new761 (p : Nat) (hp : p ∈ PL13) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN719.split719
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN727.split727
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN733.split733
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN739.split739
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN743.split743
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN751.split751
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN757.split757
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN761.split761
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 761: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto761 (p : Nat)
    (hp : (((((((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ SplitUpTo563.PL9) ∨ p ∈ SplitUpTo607.PL10) ∨ p ∈ SplitUpTo653.PL11) ∨ p ∈ SplitUpTo709.PL12) ∨ p ∈ PL13) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo709.upto709 p h
  | Or.inr h => new761 p h

end SplitUpTo761

#print axioms SplitUpTo761.new761
#print axioms SplitUpTo761.upto761
