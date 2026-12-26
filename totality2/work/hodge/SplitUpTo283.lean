import hodge.SplitUpTo227
import hodge.MailletSplitP229
import hodge.MailletSplitP233
import hodge.MailletSplitP239
import hodge.MailletSplitP241
import hodge.MailletSplitP251
import hodge.MailletSplitP257
import hodge.MailletSplitP263
import hodge.MailletSplitP269
import hodge.MailletSplitP271
import hodge.MailletSplitP277
import hodge.MailletSplitP281
import hodge.MailletSplitP283

/-
  hodge/SplitUpTo283.lean — T41 (goals G529b, G526b up to 283): the statement of hodge/SplitUpTo227 extended to every
  odd prime p < 293, with the block Maillet certificates hodge/MailletSplitP<p> for p = 229, …, 283.
    PL2, new283, upto283
  Lean 4 core.
-/

namespace SplitUpTo283
open SplitUpTo227

/-- the primes 229 ≤ p < 293 -/
def PL2 : List Nat := [229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

theorem new283 (p : Nat) (hp : p ∈ PL2) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact ⟨MailletSplitP229.all_pairs, MailletSplitP229.split24⟩
  | tail _ hp =>
    cases hp with
    | head => exact ⟨MailletSplitP233.all_pairs, MailletSplitP233.split24⟩
    | tail _ hp =>
      cases hp with
      | head => exact ⟨MailletSplitP239.all_pairs, MailletSplitP239.split24⟩
      | tail _ hp =>
        cases hp with
        | head => exact ⟨MailletSplitP241.all_pairs, MailletSplitP241.split24⟩
        | tail _ hp =>
          cases hp with
          | head => exact ⟨MailletSplitP251.all_pairs, MailletSplitP251.split24⟩
          | tail _ hp =>
            cases hp with
            | head => exact ⟨MailletSplitP257.all_pairs, MailletSplitP257.split24⟩
            | tail _ hp =>
              cases hp with
              | head => exact ⟨MailletSplitP263.all_pairs, MailletSplitP263.split24⟩
              | tail _ hp =>
                cases hp with
                | head => exact ⟨MailletSplitP269.all_pairs, MailletSplitP269.split24⟩
                | tail _ hp =>
                  cases hp with
                  | head => exact ⟨MailletSplitP271.all_pairs, MailletSplitP271.split24⟩
                  | tail _ hp =>
                    cases hp with
                    | head => exact ⟨MailletSplitP277.all_pairs, MailletSplitP277.split24⟩
                    | tail _ hp =>
                      cases hp with
                      | head => exact ⟨MailletSplitP281.all_pairs, MailletSplitP281.split24⟩
                      | tail _ hp =>
                        cases hp with
                        | head => exact ⟨MailletSplitP283.all_pairs, MailletSplitP283.split24⟩
                        | tail _ hp => exact nomatch hp

/-- **For every odd prime p < 293: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto283 (p : Nat) (hp : p ∈ PL ∨ p ∈ PL2) : Pairs p ∧ Split6 p := by
  cases hp with
  | inl h => exact upto227 p h
  | inr h => exact new283 p h

end SplitUpTo283

#print axioms SplitUpTo283.new283
#print axioms SplitUpTo283.upto283
