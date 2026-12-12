import hodge.SplitUpTo877
import hodge.SplitOneN881
import hodge.SplitOneN883
import hodge.SplitOneN887
import hodge.SplitOneN907
import hodge.SplitOneN911
import hodge.SplitOneN919
import hodge.SplitOneN929
import hodge.SplitOneN937

/-
  hodge/SplitUpTo937.lean — T41 (goals G529b, G526b up to 937): the statement of hodge/SplitUpTo877 extended
  to every odd prime p ≤ 937, from the negacyclic certificates hodge/SplitOneN<p> for p = 881, 883, 887, 907, 911, 919, 929, 937.
    PL16, new937, upto937
  Lean 4 core.
-/

namespace SplitUpTo937
open SplitUpTo227

/-- the primes 881 ≤ p ≤ 937 -/
def PL16 : List Nat := [881, 883, 887, 907, 911, 919, 929, 937]

theorem new937 (p : Nat) (hp : p ∈ PL16) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN881.split881
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN883.split883
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN887.split887
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN907.split907
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN911.split911
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN919.split919
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN929.split929
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN937.split937
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 937: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto937 (p : Nat)
    (hp : ((((((((((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ SplitUpTo563.PL9) ∨ p ∈ SplitUpTo607.PL10) ∨ p ∈ SplitUpTo653.PL11) ∨ p ∈ SplitUpTo709.PL12) ∨ p ∈ SplitUpTo761.PL13) ∨ p ∈ SplitUpTo823.PL14) ∨ p ∈ SplitUpTo877.PL15) ∨ p ∈ PL16) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo877.upto877 p h
  | Or.inr h => new937 p h

end SplitUpTo937

#print axioms SplitUpTo937.new937
#print axioms SplitUpTo937.upto937
