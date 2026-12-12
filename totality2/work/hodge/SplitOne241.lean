import hodge.SplitUpTo227
import hodge.MailletSplitP241

/-
  hodge/SplitOne241.lean — T41 (goals G529b, G526b at p = 241): the statement of hodge/SplitUpTo227 at p = 241, from the
  block Maillet certificate hodge/MailletSplitP241.
  Lean 4 core.
-/

namespace SplitOne241
open SplitUpTo227

theorem split241 : Pairs 241 ∧ Split6 241 :=
  ⟨fun c hr hb => MailletSplitP241.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP241.split24 c h6 hr hb⟩

end SplitOne241

#print axioms SplitOne241.split241
