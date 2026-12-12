import hodge.SplitUpTo317
import hodge.SplitOne331
import hodge.SplitOne337
import hodge.SplitOne347
import hodge.SplitOne349

/-
  hodge/SplitUpTo349.lean — T41 (goals G529b, G526b up to 349): the statement of hodge/SplitUpTo317 extended to every
  odd prime p ≤ 349, from hodge/SplitOne<p> for p = 331, 337, 347, 349.
    PL4, new349, upto349
  Lean 4 core.
-/

namespace SplitUpTo349
open SplitUpTo227

/-- the primes 331 ≤ p ≤ 349 -/
def PL4 : List Nat := [331, 337, 347, 349]

theorem new349 (p : Nat) (hp : p ∈ PL4) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOne331.split331
  | tail _ hp =>
    cases hp with
    | head => exact SplitOne337.split337
    | tail _ hp =>
      cases hp with
      | head => exact SplitOne347.split347
      | tail _ hp =>
        cases hp with
        | head => exact SplitOne349.split349
        | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 349: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto349 (p : Nat) (hp : p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ PL4) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => upto227 p h
  | Or.inr (Or.inl h) => SplitUpTo293.new293 p h
  | Or.inr (Or.inr (Or.inl h)) => SplitUpTo317.new317 p h
  | Or.inr (Or.inr (Or.inr h)) => new349 p h

end SplitUpTo349

#print axioms SplitUpTo349.new349
#print axioms SplitUpTo349.upto349
