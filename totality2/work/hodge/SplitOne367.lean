import hodge.SplitUpTo227
import hodge.MailletSplitP367

/-
  hodge/SplitOne367.lean — T41 (goals G529b, G526b at p = 367): the statement of hodge/SplitUpTo227 at p = 367, from the
  block Maillet certificate hodge/MailletSplitP367.
  Lean 4 core.
-/

namespace SplitOne367
open SplitUpTo227

theorem split367 : Pairs 367 ∧ Split6 367 :=
  ⟨fun c hr hb => MailletSplitP367.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP367.split24 c h6 hr hb⟩

end SplitOne367

#print axioms SplitOne367.split367
