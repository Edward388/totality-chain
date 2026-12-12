import hodge.SplitUpTo937
import hodge.SplitOneN941
import hodge.SplitOneN947
import hodge.SplitOneN953
import hodge.SplitOneN967
import hodge.SplitOneN971
import hodge.SplitOneN977
import hodge.SplitOneN983
import hodge.SplitOneN991

/-
  hodge/SplitUpTo991.lean — T41 (goals G529b, G526b up to 991): the statement of hodge/SplitUpTo937 extended
  to every odd prime p ≤ 991, from the negacyclic certificates hodge/SplitOneN<p> for p = 941, 947, 953, 967, 971, 977, 983, 991.
    PL17, new991, upto991
  Lean 4 core.
-/

namespace SplitUpTo991
open SplitUpTo227

/-- the primes 941 ≤ p ≤ 991 -/
def PL17 : List Nat := [941, 947, 953, 967, 971, 977, 983, 991]

theorem new991 (p : Nat) (hp : p ∈ PL17) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN941.split941
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN947.split947
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN953.split953
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN967.split967
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN971.split971
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN977.split977
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN983.split983
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN991.split991
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 991: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto991 (p : Nat)
    (hp : (((((((((((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ SplitUpTo563.PL9) ∨ p ∈ SplitUpTo607.PL10) ∨ p ∈ SplitUpTo653.PL11) ∨ p ∈ SplitUpTo709.PL12) ∨ p ∈ SplitUpTo761.PL13) ∨ p ∈ SplitUpTo823.PL14) ∨ p ∈ SplitUpTo877.PL15) ∨ p ∈ SplitUpTo937.PL16) ∨ p ∈ PL17) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo937.upto937 p h
  | Or.inr h => new991 p h

end SplitUpTo991

#print axioms SplitUpTo991.new991
#print axioms SplitUpTo991.upto991
