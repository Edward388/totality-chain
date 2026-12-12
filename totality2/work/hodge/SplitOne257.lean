import hodge.SplitUpTo227
import hodge.MailletSplitP257

/-
  hodge/SplitOne257.lean — T41 (goals G529b, G526b at p = 257): the statement of hodge/SplitUpTo227 at p = 257, from the
  block Maillet certificate hodge/MailletSplitP257.
  Lean 4 core.
-/

namespace SplitOne257
open SplitUpTo227

theorem split257 : Pairs 257 ∧ Split6 257 :=
  ⟨fun c hr hb => MailletSplitP257.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP257.split24 c h6 hr hb⟩

end SplitOne257

#print axioms SplitOne257.split257
