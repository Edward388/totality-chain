import hodge.SplitUpTo227
import hodge.MailletSplitN479

/-
  hodge/SplitOneN479.lean — T41 (goals G529b, G526b at p = 479): the statement of hodge/SplitUpTo227 at p = 479,
  from the negacyclic Maillet certificate hodge/MailletSplitN479.
  Lean 4 core.
-/

namespace SplitOneN479
open SplitUpTo227

theorem split479 : Pairs 479 ∧ Split6 479 :=
  ⟨fun c hr hb => MailletSplitN479.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN479.split24 c h6 hr hb⟩

end SplitOneN479

#print axioms SplitOneN479.split479
