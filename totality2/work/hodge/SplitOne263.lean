import hodge.SplitUpTo227
import hodge.MailletSplitP263

/-
  hodge/SplitOne263.lean — T41 (goals G529b, G526b at p = 263): the statement of hodge/SplitUpTo227 at p = 263, from the
  block Maillet certificate hodge/MailletSplitP263.
  Lean 4 core.
-/

namespace SplitOne263
open SplitUpTo227

theorem split263 : Pairs 263 ∧ Split6 263 :=
  ⟨fun c hr hb => MailletSplitP263.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP263.split24 c h6 hr hb⟩

end SplitOne263

#print axioms SplitOne263.split263
