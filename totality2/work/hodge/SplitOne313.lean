import hodge.SplitUpTo227
import hodge.MailletSplitP313

/-
  hodge/SplitOne313.lean — T41 (goals G529b, G526b at p = 313): the statement of hodge/SplitUpTo227 at p = 313, from the
  block Maillet certificate hodge/MailletSplitP313.
  Lean 4 core.
-/

namespace SplitOne313
open SplitUpTo227

theorem split313 : Pairs 313 ∧ Split6 313 :=
  ⟨fun c hr hb => MailletSplitP313.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP313.split24 c h6 hr hb⟩

end SplitOne313

#print axioms SplitOne313.split313
