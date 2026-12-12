import hodge.SplitUpTo227
import hodge.MailletSplitP389

/-
  hodge/SplitOne389.lean — T41 (goals G529b, G526b at p = 389): the statement of hodge/SplitUpTo227 at p = 389, from the
  block Maillet certificate hodge/MailletSplitP389.
  Lean 4 core.
-/

namespace SplitOne389
open SplitUpTo227

theorem split389 : Pairs 389 ∧ Split6 389 :=
  ⟨fun c hr hb => MailletSplitP389.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP389.split24 c h6 hr hb⟩

end SplitOne389

#print axioms SplitOne389.split389
