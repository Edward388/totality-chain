import hodge.SplitUpTo227
import hodge.SplitOne229
import hodge.SplitOne233
import hodge.SplitOne239
import hodge.SplitOne241
import hodge.SplitOne251
import hodge.SplitOne257
import hodge.SplitOne263
import hodge.SplitOne269
import hodge.SplitOne271
import hodge.SplitOne277
import hodge.SplitOne281
import hodge.SplitOne283
import hodge.SplitOne293

/-
  hodge/SplitUpTo293.lean — T41 (goals G529b, G526b up to 293): the statement of hodge/SplitUpTo227 extended to every
  odd prime p ≤ 293, from hodge/SplitOne<p> for p = 229, …, 293.
    PL2, new293, upto293
  Lean 4 core.
-/

namespace SplitUpTo293
open SplitUpTo227

/-- the primes 229 ≤ p ≤ 293 -/
def PL2 : List Nat := [229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

theorem new293 (p : Nat) (hp : p ∈ PL2) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact SplitOne229.split229
  | tail _ hp =>
    cases hp with
    | head => exact SplitOne233.split233
    | tail _ hp =>
      cases hp with
      | head => exact SplitOne239.split239
      | tail _ hp =>
        cases hp with
        | head => exact SplitOne241.split241
        | tail _ hp =>
          cases hp with
          | head => exact SplitOne251.split251
          | tail _ hp =>
            cases hp with
            | head => exact SplitOne257.split257
            | tail _ hp =>
              cases hp with
              | head => exact SplitOne263.split263
              | tail _ hp =>
                cases hp with
                | head => exact SplitOne269.split269
                | tail _ hp =>
                  cases hp with
                  | head => exact SplitOne271.split271
                  | tail _ hp =>
                    cases hp with
                    | head => exact SplitOne277.split277
                    | tail _ hp =>
                      cases hp with
                      | head => exact SplitOne281.split281
                      | tail _ hp =>
                        cases hp with
                        | head => exact SplitOne283.split283
                        | tail _ hp =>
                          cases hp with
                          | head => exact SplitOne293.split293
                          | tail _ hp =>
                            exact nomatch hp

/-- **For every odd prime p ≤ 293: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto293 (p : Nat) (hp : p ∈ PL ∨ p ∈ PL2) : Pairs p ∧ Split6 p :=
  match hp with
  | Or.inl h => upto227 p h
  | Or.inr h => new293 p h

end SplitUpTo293

#print axioms SplitUpTo293.new293
#print axioms SplitUpTo293.upto293
