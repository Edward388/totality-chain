/-
  hodge/SplitUpTo227.lean — T41 (goals G529b, G526b up to 227): for every odd prime p < 229 (the 48 primes listed),
  every balanced list with entries in (0, p) is a union of complementary pairs (at every length) and every balanced
  6-list has a 2 + 4 split — collected from the Maillet certificates hodge/MailletSplitP<p>.
    PL, Pairs, Split6, upto227
  Lean 4 core.
-/
import hodge.MailletSplitP3
import hodge.MailletSplitP5
import hodge.MailletSplitP7
import hodge.MailletSplitP11
import hodge.MailletSplitP13
import hodge.MailletSplitP17
import hodge.MailletSplitP19
import hodge.MailletSplitP23
import hodge.MailletSplitP29
import hodge.MailletSplitP31
import hodge.MailletSplitP37
import hodge.MailletSplitP41
import hodge.MailletSplitP43
import hodge.MailletSplitP47
import hodge.MailletSplitP53
import hodge.MailletSplitP59
import hodge.MailletSplitP61
import hodge.MailletSplitP67
import hodge.MailletSplitP71
import hodge.MailletSplitP73
import hodge.MailletSplitP79
import hodge.MailletSplitP83
import hodge.MailletSplitP89
import hodge.MailletSplitP97
import hodge.MailletSplitP101
import hodge.MailletSplitP103
import hodge.MailletSplitP107
import hodge.MailletSplitP109
import hodge.MailletSplitP113
import hodge.MailletSplitP127
import hodge.MailletSplitP131
import hodge.MailletSplitP137
import hodge.MailletSplitP139
import hodge.MailletSplitP149
import hodge.MailletSplitP151
import hodge.MailletSplitP157
import hodge.MailletSplitP163
import hodge.MailletSplitP167
import hodge.MailletSplitP173
import hodge.MailletSplitP179
import hodge.MailletSplitP181
import hodge.MailletSplitP191
import hodge.MailletSplitP193
import hodge.MailletSplitP197
import hodge.MailletSplitP199
import hodge.MailletSplitP211
import hodge.MailletSplitP223
import hodge.MailletSplitP227

namespace SplitUpTo227

/-- the odd primes below 229 -/
def PL : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]

/-- balanced lists are unions of complementary pairs -/
def Pairs (p : Nat) : Prop := ∀ c : List Nat, c.all (PairsSplit.inR p) = true → Indecomp.bal p c = true →
  PairsSplit.allPairs p (c.length + 1) c = true

/-- balanced 6-lists have a 2 + 4 split -/
def Split6 (p : Nat) : Prop := ∀ c : List Nat, c.length = 6 → c.all (PairsSplit.inR p) = true →
  Indecomp.bal p c = true → Split24.has24 p c = true

/-- **For every odd prime p < 229: balanced lists are pair unions and balanced 6-lists split as 2 + 4.** -/
theorem upto227 (p : Nat) (hp : p ∈ PL) : Pairs p ∧ Split6 p := by
  cases hp with
  | head => exact ⟨MailletSplitP3.all_pairs, MailletSplitP3.split24⟩
  | tail _ hp =>
    cases hp with
    | head => exact ⟨MailletSplitP5.all_pairs, MailletSplitP5.split24⟩
    | tail _ hp =>
      cases hp with
      | head => exact ⟨MailletSplitP7.all_pairs, MailletSplitP7.split24⟩
      | tail _ hp =>
        cases hp with
        | head => exact ⟨MailletSplitP11.all_pairs, MailletSplitP11.split24⟩
        | tail _ hp =>
          cases hp with
          | head => exact ⟨MailletSplitP13.all_pairs, MailletSplitP13.split24⟩
          | tail _ hp =>
            cases hp with
            | head => exact ⟨MailletSplitP17.all_pairs, MailletSplitP17.split24⟩
            | tail _ hp =>
              cases hp with
              | head => exact ⟨MailletSplitP19.all_pairs, MailletSplitP19.split24⟩
              | tail _ hp =>
                cases hp with
                | head => exact ⟨MailletSplitP23.all_pairs, MailletSplitP23.split24⟩
                | tail _ hp =>
                  cases hp with
                  | head => exact ⟨MailletSplitP29.all_pairs, MailletSplitP29.split24⟩
                  | tail _ hp =>
                    cases hp with
                    | head => exact ⟨MailletSplitP31.all_pairs, MailletSplitP31.split24⟩
                    | tail _ hp =>
                      cases hp with
                      | head => exact ⟨MailletSplitP37.all_pairs, MailletSplitP37.split24⟩
                      | tail _ hp =>
                        cases hp with
                        | head => exact ⟨MailletSplitP41.all_pairs, MailletSplitP41.split24⟩
                        | tail _ hp =>
                          cases hp with
                          | head => exact ⟨MailletSplitP43.all_pairs, MailletSplitP43.split24⟩
                          | tail _ hp =>
                            cases hp with
                            | head => exact ⟨MailletSplitP47.all_pairs, MailletSplitP47.split24⟩
                            | tail _ hp =>
                              cases hp with
                              | head => exact ⟨MailletSplitP53.all_pairs, MailletSplitP53.split24⟩
                              | tail _ hp =>
                                cases hp with
                                | head => exact ⟨MailletSplitP59.all_pairs, MailletSplitP59.split24⟩
                                | tail _ hp =>
                                  cases hp with
                                  | head => exact ⟨MailletSplitP61.all_pairs, MailletSplitP61.split24⟩
                                  | tail _ hp =>
                                    cases hp with
                                    | head => exact ⟨MailletSplitP67.all_pairs, MailletSplitP67.split24⟩
                                    | tail _ hp =>
                                      cases hp with
                                      | head => exact ⟨MailletSplitP71.all_pairs, MailletSplitP71.split24⟩
                                      | tail _ hp =>
                                        cases hp with
                                        | head => exact ⟨MailletSplitP73.all_pairs, MailletSplitP73.split24⟩
                                        | tail _ hp =>
                                          cases hp with
                                          | head => exact ⟨MailletSplitP79.all_pairs, MailletSplitP79.split24⟩
                                          | tail _ hp =>
                                            cases hp with
                                            | head => exact ⟨MailletSplitP83.all_pairs, MailletSplitP83.split24⟩
                                            | tail _ hp =>
                                              cases hp with
                                              | head => exact ⟨MailletSplitP89.all_pairs, MailletSplitP89.split24⟩
                                              | tail _ hp =>
                                                cases hp with
                                                | head => exact ⟨MailletSplitP97.all_pairs, MailletSplitP97.split24⟩
                                                | tail _ hp =>
                                                  cases hp with
                                                  | head => exact ⟨MailletSplitP101.all_pairs, MailletSplitP101.split24⟩
                                                  | tail _ hp =>
                                                    cases hp with
                                                    | head => exact ⟨MailletSplitP103.all_pairs, MailletSplitP103.split24⟩
                                                    | tail _ hp =>
                                                      cases hp with
                                                      | head => exact ⟨MailletSplitP107.all_pairs, MailletSplitP107.split24⟩
                                                      | tail _ hp =>
                                                        cases hp with
                                                        | head => exact ⟨MailletSplitP109.all_pairs, MailletSplitP109.split24⟩
                                                        | tail _ hp =>
                                                          cases hp with
                                                          | head => exact ⟨MailletSplitP113.all_pairs, MailletSplitP113.split24⟩
                                                          | tail _ hp =>
                                                            cases hp with
                                                            | head => exact ⟨MailletSplitP127.all_pairs, MailletSplitP127.split24⟩
                                                            | tail _ hp =>
                                                              cases hp with
                                                              | head => exact ⟨MailletSplitP131.all_pairs, MailletSplitP131.split24⟩
                                                              | tail _ hp =>
                                                                cases hp with
                                                                | head => exact ⟨MailletSplitP137.all_pairs, MailletSplitP137.split24⟩
                                                                | tail _ hp =>
                                                                  cases hp with
                                                                  | head => exact ⟨MailletSplitP139.all_pairs, MailletSplitP139.split24⟩
                                                                  | tail _ hp =>
                                                                    cases hp with
                                                                    | head => exact ⟨MailletSplitP149.all_pairs, MailletSplitP149.split24⟩
                                                                    | tail _ hp =>
                                                                      cases hp with
                                                                      | head => exact ⟨MailletSplitP151.all_pairs, MailletSplitP151.split24⟩
                                                                      | tail _ hp =>
                                                                        cases hp with
                                                                        | head => exact ⟨MailletSplitP157.all_pairs, MailletSplitP157.split24⟩
                                                                        | tail _ hp =>
                                                                          cases hp with
                                                                          | head => exact ⟨MailletSplitP163.all_pairs, MailletSplitP163.split24⟩
                                                                          | tail _ hp =>
                                                                            cases hp with
                                                                            | head => exact ⟨MailletSplitP167.all_pairs, MailletSplitP167.split24⟩
                                                                            | tail _ hp =>
                                                                              cases hp with
                                                                              | head => exact ⟨MailletSplitP173.all_pairs, MailletSplitP173.split24⟩
                                                                              | tail _ hp =>
                                                                                cases hp with
                                                                                | head => exact ⟨MailletSplitP179.all_pairs, MailletSplitP179.split24⟩
                                                                                | tail _ hp =>
                                                                                  cases hp with
                                                                                  | head => exact ⟨MailletSplitP181.all_pairs, MailletSplitP181.split24⟩
                                                                                  | tail _ hp =>
                                                                                    cases hp with
                                                                                    | head => exact ⟨MailletSplitP191.all_pairs, MailletSplitP191.split24⟩
                                                                                    | tail _ hp =>
                                                                                      cases hp with
                                                                                      | head => exact ⟨MailletSplitP193.all_pairs, MailletSplitP193.split24⟩
                                                                                      | tail _ hp =>
                                                                                        cases hp with
                                                                                        | head => exact ⟨MailletSplitP197.all_pairs, MailletSplitP197.split24⟩
                                                                                        | tail _ hp =>
                                                                                          cases hp with
                                                                                          | head => exact ⟨MailletSplitP199.all_pairs, MailletSplitP199.split24⟩
                                                                                          | tail _ hp =>
                                                                                            cases hp with
                                                                                            | head => exact ⟨MailletSplitP211.all_pairs, MailletSplitP211.split24⟩
                                                                                            | tail _ hp =>
                                                                                              cases hp with
                                                                                              | head => exact ⟨MailletSplitP223.all_pairs, MailletSplitP223.split24⟩
                                                                                              | tail _ hp =>
                                                                                                cases hp with
                                                                                                | head => exact ⟨MailletSplitP227.all_pairs, MailletSplitP227.split24⟩
                                                                                                | tail _ hp =>
                                                                                                  exact nomatch hp

end SplitUpTo227

#print axioms SplitUpTo227.upto227
