import hodge.SplitUpTo227
import hodge.MailletSplitN571

/-
  hodge/SplitOneN571.lean — T41 (goals G529b, G526b at p = 571): the statement of hodge/SplitUpTo227 at p = 571,
  from the negacyclic Maillet certificate hodge/MailletSplitN571.
  Lean 4 core.
-/

namespace SplitOneN571
open SplitUpTo227

theorem split571 : Pairs 571 ∧ Split6 571 :=
  ⟨fun c hr hb => MailletSplitN571.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN571.split24 c h6 hr hb⟩

end SplitOneN571

#print axioms SplitOneN571.split571
