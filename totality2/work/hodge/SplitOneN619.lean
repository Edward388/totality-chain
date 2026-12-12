import hodge.SplitUpTo227
import hodge.MailletSplitN619

/-
  hodge/SplitOneN619.lean — T41 (goals G529b, G526b at p = 619): the statement of hodge/SplitUpTo227 at p = 619,
  from the negacyclic Maillet certificate hodge/MailletSplitN619.
  Lean 4 core.
-/

namespace SplitOneN619
open SplitUpTo227

theorem split619 : Pairs 619 ∧ Split6 619 :=
  ⟨fun c hr hb => MailletSplitN619.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN619.split24 c h6 hr hb⟩

end SplitOneN619

#print axioms SplitOneN619.split619
