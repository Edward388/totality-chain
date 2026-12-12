import hodge.SplitUpTo293
import hodge.SplitOne307
import hodge.SplitOne311
import hodge.SplitOne313
import hodge.SplitOne317

/-
  hodge/SplitUpTo317.lean — T41 (goals G529b, G526b up to 317): the statement of hodge/SplitUpTo293 extended to every
  odd prime p ≤ 317, from hodge/SplitOne<p> for p = 307, 311, 313, 317.
    PL3, new317, upto317
  Lean 4 core.
-/

namespace SplitUpTo317
open SplitUpTo227

/-- the primes 307 ≤ p ≤ 317 -/
def PL3 : List Nat := [307, 311, 313, 317]

theorem new317 (p : Nat) (hp : p ∈ PL3) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOne307.split307
  | tail _ hp =>
    cases hp with
    | head => exact SplitOne311.split311
    | tail _ hp =>
      cases hp with
      | head => exact SplitOne313.split313
      | tail _ hp =>
        cases hp with
        | head => exact SplitOne317.split317
        | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 317: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto317 (p : Nat) (hp : p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ PL3) : Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => upto227 p h
  | Or.inr (Or.inl h) => SplitUpTo293.new293 p h
  | Or.inr (Or.inr h) => new317 p h

end SplitUpTo317

#print axioms SplitUpTo317.new317
#print axioms SplitUpTo317.upto317
