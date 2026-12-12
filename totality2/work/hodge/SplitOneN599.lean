import hodge.SplitUpTo227
import hodge.MailletSplitN599

/-
  hodge/SplitOneN599.lean — T41 (goals G529b, G526b at p = 599): the statement of hodge/SplitUpTo227 at p = 599,
  from the negacyclic Maillet certificate hodge/MailletSplitN599.
  Lean 4 core.
-/

namespace SplitOneN599
open SplitUpTo227

theorem split599 : Pairs 599 ∧ Split6 599 :=
  ⟨fun c hr hb => MailletSplitN599.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN599.split24 c h6 hr hb⟩

end SplitOneN599

#print axioms SplitOneN599.split599
