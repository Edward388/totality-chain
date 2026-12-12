import hodge.SplitUpTo227
import hodge.MailletSplitP229

/-
  hodge/SplitOne229.lean — T41 (goals G529b, G526b at p = 229): the statement of hodge/SplitUpTo227 at p = 229, from the
  block Maillet certificate hodge/MailletSplitP229.
  Lean 4 core.
-/

namespace SplitOne229
open SplitUpTo227

theorem split229 : Pairs 229 ∧ Split6 229 :=
  ⟨fun c hr hb => MailletSplitP229.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP229.split24 c h6 hr hb⟩

end SplitOne229

#print axioms SplitOne229.split229
