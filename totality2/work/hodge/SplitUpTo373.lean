import hodge.SplitUpTo349
import hodge.SplitOne353
import hodge.SplitOne359
import hodge.SplitOne367
import hodge.SplitOne373

/-
  hodge/SplitUpTo373.lean — T41 (goals G529b, G526b up to 373): the statement of hodge/SplitUpTo349 extended to every
  odd prime p ≤ 373, from hodge/SplitOne<p> for p = 353, 359, 367, 373.
    PL5, new373, upto373
  Lean 4 core.
-/

namespace SplitUpTo373
open SplitUpTo227

/-- the primes 353 ≤ p ≤ 373 -/
def PL5 : List Nat := [353, 359, 367, 373]

theorem new373 (p : Nat) (hp : p ∈ PL5) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOne353.split353
  | tail _ hp =>
    cases hp with
    | head => exact SplitOne359.split359
    | tail _ hp =>
      cases hp with
      | head => exact SplitOne367.split367
      | tail _ hp =>
        cases hp with
        | head => exact SplitOne373.split373
        | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 373: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto373 (p : Nat) (hp : (p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ PL5) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo349.upto349 p h
  | Or.inr h => new373 p h

end SplitUpTo373

#print axioms SplitUpTo373.new373
#print axioms SplitUpTo373.upto373
