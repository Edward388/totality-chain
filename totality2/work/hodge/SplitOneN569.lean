import hodge.SplitUpTo227
import hodge.MailletSplitN569

/-
  hodge/SplitOneN569.lean — T41 (goals G529b, G526b at p = 569): the statement of hodge/SplitUpTo227 at p = 569,
  from the negacyclic Maillet certificate hodge/MailletSplitN569.
  Lean 4 core.
-/

namespace SplitOneN569
open SplitUpTo227

theorem split569 : Pairs 569 ∧ Split6 569 :=
  ⟨fun c hr hb => MailletSplitN569.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN569.split24 c h6 hr hb⟩

end SplitOneN569

#print axioms SplitOneN569.split569
