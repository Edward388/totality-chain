import hodge.SplitUpTo227
import hodge.MailletSplitN937

/-
  hodge/SplitOneN937.lean — T41 (goals G529b, G526b at p = 937): the statement of hodge/SplitUpTo227 at p = 937,
  from the negacyclic Maillet certificate hodge/MailletSplitN937.
  Lean 4 core.
-/

namespace SplitOneN937
open SplitUpTo227

theorem split937 : Pairs 937 ∧ Split6 937 :=
  ⟨fun c hr hb => MailletSplitN937.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN937.split24 c h6 hr hb⟩

end SplitOneN937

#print axioms SplitOneN937.split937
