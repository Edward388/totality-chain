import hodge.SplitUpTo227
import hodge.MailletSplitP337

/-
  hodge/SplitOne337.lean — T41 (goals G529b, G526b at p = 337): the statement of hodge/SplitUpTo227 at p = 337, from the
  block Maillet certificate hodge/MailletSplitP337.
  Lean 4 core.
-/

namespace SplitOne337
open SplitUpTo227

theorem split337 : Pairs 337 ∧ Split6 337 :=
  ⟨fun c hr hb => MailletSplitP337.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP337.split24 c h6 hr hb⟩

end SplitOne337

#print axioms SplitOne337.split337
