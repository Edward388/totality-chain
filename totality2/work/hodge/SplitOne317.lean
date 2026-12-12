import hodge.SplitUpTo227
import hodge.MailletSplitP317

/-
  hodge/SplitOne317.lean — T41 (goals G529b, G526b at p = 317): the statement of hodge/SplitUpTo227 at p = 317, from the
  block Maillet certificate hodge/MailletSplitP317.
  Lean 4 core.
-/

namespace SplitOne317
open SplitUpTo227

theorem split317 : Pairs 317 ∧ Split6 317 :=
  ⟨fun c hr hb => MailletSplitP317.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP317.split24 c h6 hr hb⟩

end SplitOne317

#print axioms SplitOne317.split317
