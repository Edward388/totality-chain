import hodge.SplitUpTo823
import hodge.SplitOneN827
import hodge.SplitOneN829
import hodge.SplitOneN839
import hodge.SplitOneN853
import hodge.SplitOneN857
import hodge.SplitOneN859
import hodge.SplitOneN863
import hodge.SplitOneN877

/-
  hodge/SplitUpTo877.lean — T41 (goals G529b, G526b up to 877): the statement of hodge/SplitUpTo823 extended
  to every odd prime p ≤ 877, from the negacyclic certificates hodge/SplitOneN<p> for p = 827, 829, 839, 853, 857, 859, 863, 877.
    PL15, new877, upto877
  Lean 4 core.
-/

namespace SplitUpTo877
open SplitUpTo227

/-- the primes 827 ≤ p ≤ 877 -/
def PL15 : List Nat := [827, 829, 839, 853, 857, 859, 863, 877]

theorem new877 (p : Nat) (hp : p ∈ PL15) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN827.split827
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN829.split829
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN839.split839
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN853.split853
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN857.split857
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN859.split859
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN863.split863
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN877.split877
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 877: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto877 (p : Nat)
    (hp : (((((((((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ SplitUpTo563.PL9) ∨ p ∈ SplitUpTo607.PL10) ∨ p ∈ SplitUpTo653.PL11) ∨ p ∈ SplitUpTo709.PL12) ∨ p ∈ SplitUpTo761.PL13) ∨ p ∈ SplitUpTo823.PL14) ∨ p ∈ PL15) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo823.upto823 p h
  | Or.inr h => new877 p h

end SplitUpTo877

#print axioms SplitUpTo877.new877
#print axioms SplitUpTo877.upto877
