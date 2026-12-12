import hodge.SplitUpTo227
import hodge.MailletSplitP373

/-
  hodge/SplitOne373.lean — T41 (goals G529b, G526b at p = 373): the statement of hodge/SplitUpTo227 at p = 373, from the
  block Maillet certificate hodge/MailletSplitP373.
  Lean 4 core.
-/

namespace SplitOne373
open SplitUpTo227

theorem split373 : Pairs 373 ∧ Split6 373 :=
  ⟨fun c hr hb => MailletSplitP373.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP373.split24 c h6 hr hb⟩

end SplitOne373

#print axioms SplitOne373.split373
