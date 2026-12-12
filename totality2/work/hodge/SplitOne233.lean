import hodge.SplitUpTo227
import hodge.MailletSplitP233

/-
  hodge/SplitOne233.lean — T41 (goals G529b, G526b at p = 233): the statement of hodge/SplitUpTo227 at p = 233, from the
  block Maillet certificate hodge/MailletSplitP233.
  Lean 4 core.
-/

namespace SplitOne233
open SplitUpTo227

theorem split233 : Pairs 233 ∧ Split6 233 :=
  ⟨fun c hr hb => MailletSplitP233.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP233.split24 c h6 hr hb⟩

end SplitOne233

#print axioms SplitOne233.split233
