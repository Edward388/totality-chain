import hodge.SplitUpTo227
import hodge.MailletSplitN587

/-
  hodge/SplitOneN587.lean — T41 (goals G529b, G526b at p = 587): the statement of hodge/SplitUpTo227 at p = 587,
  from the negacyclic Maillet certificate hodge/MailletSplitN587.
  Lean 4 core.
-/

namespace SplitOneN587
open SplitUpTo227

theorem split587 : Pairs 587 ∧ Split6 587 :=
  ⟨fun c hr hb => MailletSplitN587.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN587.split24 c h6 hr hb⟩

end SplitOneN587

#print axioms SplitOneN587.split587
