import hodge.SplitUpTo397
import hodge.SplitOneN401
import hodge.SplitOneN409
import hodge.SplitOneN419
import hodge.SplitOneN421
import hodge.SplitOneN431
import hodge.SplitOneN433
import hodge.SplitOneN439
import hodge.SplitOneN443
import hodge.SplitOneN449

/-
  hodge/SplitUpTo449.lean — T41 (goals G529b, G526b up to 449): the statement of hodge/SplitUpTo397 extended
  to every odd prime p ≤ 449, from the negacyclic certificates hodge/SplitOneN<p> for p = 401, 409, 419, 421, 431, 433, 439, 443, 449.
    PL7, new449, upto449
  Lean 4 core.
-/

namespace SplitUpTo449
open SplitUpTo227

/-- the primes 401 ≤ p ≤ 449 -/
def PL7 : List Nat := [401, 409, 419, 421, 431, 433, 439, 443, 449]

theorem new449 (p : Nat) (hp : p ∈ PL7) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOneN401.split401
  | tail _ hp =>
    cases hp with
    | head => exact SplitOneN409.split409
    | tail _ hp =>
      cases hp with
      | head => exact SplitOneN419.split419
      | tail _ hp =>
        cases hp with
        | head => exact SplitOneN421.split421
        | tail _ hp =>
          cases hp with
          | head => exact SplitOneN431.split431
          | tail _ hp =>
            cases hp with
            | head => exact SplitOneN433.split433
            | tail _ hp =>
              cases hp with
              | head => exact SplitOneN439.split439
              | tail _ hp =>
                cases hp with
                | head => exact SplitOneN443.split443
                | tail _ hp =>
                  cases hp with
                  | head => exact SplitOneN449.split449
                  | tail _ hp => exact nomatch hp

/-- **For every odd prime p ≤ 449: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto449 (p : Nat)
    (hp : (((p ∈ PL ∨ p ∈ SplitUpTo293.PL2 ∨ p ∈ SplitUpTo317.PL3 ∨ p ∈ SplitUpTo349.PL4) ∨ p ∈ SplitUpTo373.PL5) ∨ p ∈ SplitUpTo397.PL6) ∨ p ∈ PL7) :
    Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => SplitUpTo397.upto397 p h
  | Or.inr h => new449 p h

end SplitUpTo449

#print axioms SplitUpTo449.new449
#print axioms SplitUpTo449.upto449
