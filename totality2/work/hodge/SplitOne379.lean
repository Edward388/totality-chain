import hodge.SplitUpTo227
import hodge.MailletSplitP379

/-
  hodge/SplitOne379.lean — T41 (goals G529b, G526b at p = 379): the statement of hodge/SplitUpTo227 at p = 379, from the
  block Maillet certificate hodge/MailletSplitP379.
  Lean 4 core.
-/

namespace SplitOne379
open SplitUpTo227

theorem split379 : Pairs 379 ∧ Split6 379 :=
  ⟨fun c hr hb => MailletSplitP379.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP379.split24 c h6 hr hb⟩

end SplitOne379

#print axioms SplitOne379.split379
