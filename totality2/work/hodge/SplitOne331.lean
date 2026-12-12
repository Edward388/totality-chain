import hodge.SplitUpTo227
import hodge.MailletSplitP331

/-
  hodge/SplitOne331.lean — T41 (goals G529b, G526b at p = 331): the statement of hodge/SplitUpTo227 at p = 331, from the
  block Maillet certificate hodge/MailletSplitP331.
  Lean 4 core.
-/

namespace SplitOne331
open SplitUpTo227

theorem split331 : Pairs 331 ∧ Split6 331 :=
  ⟨fun c hr hb => MailletSplitP331.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP331.split24 c h6 hr hb⟩

end SplitOne331

#print axioms SplitOne331.split331
