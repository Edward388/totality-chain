import hodge.SplitUpTo373
import hodge.SplitOne379
import hodge.SplitOne383
import hodge.SplitOne389
import hodge.SplitOne397

/-
  hodge/SplitUpTo397.lean — T41 (goals G529b, G526b up to 397): the statement of hodge/SplitUpTo373 extended to every
  odd prime p ≤ 397, from hodge/SplitOne<p> for p = 379, 383, 389, 397.
    PL6, new397, upto397
  Lean 4 core.
-/

namespace SplitUpTo397
open SplitUpTo227

/-- the primes 379 ≤ p ≤ 397 -/
def PL6 : List Nat := [379, 383, 389, 397]

theorem new397 (p : Nat) (hp : p ∈ PL6) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOne379.split379
  | tail _ hp =>
    cases hp with
    | head => exact SplitOne383.split383
    | tail _ hp =>
      cases hp with
      | head => exact SplitOne389.split389
      | tail _ hp =>
        cases hp with
        | head => exact SplitOne397.split397
        | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 397: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto397 (p : Nat)
    (hp : ((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ PL6) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo373.upto373 p h
  | Or.inr h => new397 p h

end SplitUpTo397

#print axioms SplitUpTo397.new397
#print axioms SplitUpTo397.upto397
