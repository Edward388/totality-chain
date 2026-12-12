import hodge.SplitUpTo227
import hodge.MailletSplitP293

/-
  hodge/SplitOne293.lean — T41 (goals G529b, G526b at p = 293): the statement of hodge/SplitUpTo227 at p = 293, from the
  block Maillet certificate hodge/MailletSplitP293.
  Lean 4 core.
-/

namespace SplitOne293
open SplitUpTo227

theorem split293 : Pairs 293 ∧ Split6 293 :=
  ⟨fun c hr hb => MailletSplitP293.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP293.split24 c h6 hr hb⟩

end SplitOne293

#print axioms SplitOne293.split293
