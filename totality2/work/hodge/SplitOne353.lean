import hodge.SplitUpTo227
import hodge.MailletSplitP353

/-
  hodge/SplitOne353.lean — T41 (goals G529b, G526b at p = 353): the statement of hodge/SplitUpTo227 at p = 353, from the
  block Maillet certificate hodge/MailletSplitP353.
  Lean 4 core.
-/

namespace SplitOne353
open SplitUpTo227

theorem split353 : Pairs 353 ∧ Split6 353 :=
  ⟨fun c hr hb => MailletSplitP353.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP353.split24 c h6 hr hb⟩

end SplitOne353

#print axioms SplitOne353.split353
