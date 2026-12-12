import hodge.SplitUpTo227
import hodge.MailletSplitP359

/-
  hodge/SplitOne359.lean — T41 (goals G529b, G526b at p = 359): the statement of hodge/SplitUpTo227 at p = 359, from the
  block Maillet certificate hodge/MailletSplitP359.
  Lean 4 core.
-/

namespace SplitOne359
open SplitUpTo227

theorem split359 : Pairs 359 ∧ Split6 359 :=
  ⟨fun c hr hb => MailletSplitP359.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP359.split24 c h6 hr hb⟩

end SplitOne359

#print axioms SplitOne359.split359
