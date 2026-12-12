import hodge.SplitUpTo227
import hodge.MailletSplitP269

/-
  hodge/SplitOne269.lean — T41 (goals G529b, G526b at p = 269): the statement of hodge/SplitUpTo227 at p = 269, from the
  block Maillet certificate hodge/MailletSplitP269.
  Lean 4 core.
-/

namespace SplitOne269
open SplitUpTo227

theorem split269 : Pairs 269 ∧ Split6 269 :=
  ⟨fun c hr hb => MailletSplitP269.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP269.split24 c h6 hr hb⟩

end SplitOne269

#print axioms SplitOne269.split269
