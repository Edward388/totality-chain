import hodge.SplitUpTo227
import hodge.MailletSplitP307

/-
  hodge/SplitOne307.lean — T41 (goals G529b, G526b at p = 307): the statement of hodge/SplitUpTo227 at p = 307, from the
  block Maillet certificate hodge/MailletSplitP307.
  Lean 4 core.
-/

namespace SplitOne307
open SplitUpTo227

theorem split307 : Pairs 307 ∧ Split6 307 :=
  ⟨fun c hr hb => MailletSplitP307.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP307.split24 c h6 hr hb⟩

end SplitOne307

#print axioms SplitOne307.split307
