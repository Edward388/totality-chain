import hodge.SplitUpTo227
import hodge.MailletSplitP347

/-
  hodge/SplitOne347.lean — T41 (goals G529b, G526b at p = 347): the statement of hodge/SplitUpTo227 at p = 347, from the
  block Maillet certificate hodge/MailletSplitP347.
  Lean 4 core.
-/

namespace SplitOne347
open SplitUpTo227

theorem split347 : Pairs 347 ∧ Split6 347 :=
  ⟨fun c hr hb => MailletSplitP347.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP347.split24 c h6 hr hb⟩

end SplitOne347

#print axioms SplitOne347.split347
