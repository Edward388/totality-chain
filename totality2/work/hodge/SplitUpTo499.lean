import hodge.SplitUpTo449
import hodge.SplitOneN457
import hodge.SplitOneN461
import hodge.SplitOneN463
import hodge.SplitOneN467
import hodge.SplitOneN479
import hodge.SplitOneN487
import hodge.SplitOneN491
import hodge.SplitOneN499

/-
  hodge/SplitUpTo499.lean — T41 (goals G529b, G526b up to 499): the statement of hodge/SplitUpTo449 extended
  to every odd prime p ≤ 499, from the negacyclic certificates hodge/SplitOneN<p> for p = 457, 461, 463, 467, 479, 487, 491, 499.
    PL8, new499, upto499
  Lean 4 core.
-/

namespace SplitUpTo499
open SplitUpTo227

/-- the primes 457 ≤ p ≤ 499 -/
def PL8 : List Nat := [457, 461, 463, 467, 479, 487, 491, 499]

theorem new499 (p : Nat) (hp : p ∈ PL8) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN457.split457
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN461.split461
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN463.split463
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN467.split467
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN479.split479
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN487.split487
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN491.split491
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN499.split499
                | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 499: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto499 (p : Nat)
    (hp : ((((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ SplitUpTo449.PL7) ∨ p ∈ PL8) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo449.upto449 p h
  | Or.inr h => new499 p h

end SplitUpTo499

#print axioms SplitUpTo499.new499
#print axioms SplitUpTo499.upto499
