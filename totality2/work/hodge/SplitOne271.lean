import hodge.SplitUpTo227
import hodge.MailletSplitP271

/-
  hodge/SplitOne271.lean — T41 (goals G529b, G526b at p = 271): the statement of hodge/SplitUpTo227 at p = 271, from the
  block Maillet certificate hodge/MailletSplitP271.
  Lean 4 core.
-/

namespace SplitOne271
open SplitUpTo227

theorem split271 : Pairs 271 ∧ Split6 271 :=
  ⟨fun c hr hb => MailletSplitP271.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP271.split24 c h6 hr hb⟩

end SplitOne271

#print axioms SplitOne271.split271
