import hodge.SplitUpTo227
import hodge.MailletSplitN743

/-
  hodge/SplitOneN743.lean — T41 (goals G529b, G526b at p = 743): the statement of hodge/SplitUpTo227 at p = 743,
  from the negacyclic Maillet certificate hodge/MailletSplitN743.
  Lean 4 core.
-/

namespace SplitOneN743
open SplitUpTo227

theorem split743 : Pairs 743 ∧ Split6 743 :=
  ⟨fun c hr hb => MailletSplitN743.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN743.split24 c h6 hr hb⟩

end SplitOneN743

#print axioms SplitOneN743.split743
