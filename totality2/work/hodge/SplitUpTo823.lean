import hodge.SplitUpTo761
import hodge.SplitOneN769
import hodge.SplitOneN773
import hodge.SplitOneN787
import hodge.SplitOneN797
import hodge.SplitOneN809
import hodge.SplitOneN811
import hodge.SplitOneN821
import hodge.SplitOneN823

/-
  hodge/SplitUpTo823.lean — T41 (goals G529b, G526b up to 823): the statement of hodge/SplitUpTo761 extended
  to every odd prime p ≤ 823, from the negacyclic certificates hodge/SplitOneN<p> for p = 769, 773, 787, 797, 809, 811, 821, 823.
    PL14, new823, upto823
  Lean 4 core.
-/

namespace SplitUpTo823
open SplitUpTo227

/-- the primes 769 ≤ p ≤ 823 -/
def PL14 : List Nat := [769, 773, 787, 797, 809, 811, 821, 823]

theorem new823 (p : Nat) (hp : p ∈ PL14) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN769.split769
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN773.split773
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN787.split787
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN797.split797
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN809.split809
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN811.split811
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN821.split821
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN823.split823
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 823: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto823 (p : Nat)
    (hp : ((((((((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ SplitUpTo499.PL8) ∨ p ∈ SplitUpTo563.PL9) ∨ p ∈ SplitUpTo607.PL10) ∨ p ∈ SplitUpTo653.PL11) ∨ p ∈ SplitUpTo709.PL12) ∨ p ∈ SplitUpTo761.PL13) ∨ p ∈ PL14) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo761.upto761 p h
  | Or.inr h => new823 p h

end SplitUpTo823

#print axioms SplitUpTo823.new823
#print axioms SplitUpTo823.upto823
