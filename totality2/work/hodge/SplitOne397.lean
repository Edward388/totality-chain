import hodge.SplitUpTo227
import hodge.MailletSplitP397

/-
  hodge/SplitOne397.lean — T41 (goals G529b, G526b at p = 397): the statement of hodge/SplitUpTo227 at p = 397, from the
  block Maillet certificate hodge/MailletSplitP397.
  Lean 4 core.
-/

namespace SplitOne397
open SplitUpTo227

theorem split397 : Pairs 397 ∧ Split6 397 :=
  ⟨fun c hr hb => MailletSplitP397.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP397.split24 c h6 hr hb⟩

end SplitOne397

#print axioms SplitOne397.split397
