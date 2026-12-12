import hodge.SplitUpTo227
import hodge.MailletSplitP277

/-
  hodge/SplitOne277.lean — T41 (goals G529b, G526b at p = 277): the statement of hodge/SplitUpTo227 at p = 277, from the
  block Maillet certificate hodge/MailletSplitP277.
  Lean 4 core.
-/

namespace SplitOne277
open SplitUpTo227

theorem split277 : Pairs 277 ∧ Split6 277 :=
  ⟨fun c hr hb => MailletSplitP277.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP277.split24 c h6 hr hb⟩

end SplitOne277

#print axioms SplitOne277.split277
