import hodge.SplitUpTo227
import hodge.MailletSplitP281

/-
  hodge/SplitOne281.lean — T41 (goals G529b, G526b at p = 281): the statement of hodge/SplitUpTo227 at p = 281, from the
  block Maillet certificate hodge/MailletSplitP281.
  Lean 4 core.
-/

namespace SplitOne281
open SplitUpTo227

theorem split281 : Pairs 281 ∧ Split6 281 :=
  ⟨fun c hr hb => MailletSplitP281.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP281.split24 c h6 hr hb⟩

end SplitOne281

#print axioms SplitOne281.split281
