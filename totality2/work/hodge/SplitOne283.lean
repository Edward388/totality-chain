import hodge.SplitUpTo227
import hodge.MailletSplitP283

/-
  hodge/SplitOne283.lean — T41 (goals G529b, G526b at p = 283): the statement of hodge/SplitUpTo227 at p = 283, from the
  block Maillet certificate hodge/MailletSplitP283.
  Lean 4 core.
-/

namespace SplitOne283
open SplitUpTo227

theorem split283 : Pairs 283 ∧ Split6 283 :=
  ⟨fun c hr hb => MailletSplitP283.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP283.split24 c h6 hr hb⟩

end SplitOne283

#print axioms SplitOne283.split283
