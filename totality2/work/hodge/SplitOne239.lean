import hodge.SplitUpTo227
import hodge.MailletSplitP239

/-
  hodge/SplitOne239.lean — T41 (goals G529b, G526b at p = 239): the statement of hodge/SplitUpTo227 at p = 239, from the
  block Maillet certificate hodge/MailletSplitP239.
  Lean 4 core.
-/

namespace SplitOne239
open SplitUpTo227

theorem split239 : Pairs 239 ∧ Split6 239 :=
  ⟨fun c hr hb => MailletSplitP239.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP239.split24 c h6 hr hb⟩

end SplitOne239

#print axioms SplitOne239.split239
