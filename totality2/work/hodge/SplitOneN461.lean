import hodge.SplitUpTo227
import hodge.MailletSplitN461

/-
  hodge/SplitOneN461.lean — T41 (goals G529b, G526b at p = 461): the statement of hodge/SplitUpTo227 at p = 461,
  from the negacyclic Maillet certificate hodge/MailletSplitN461.
  Lean 4 core.
-/

namespace SplitOneN461
open SplitUpTo227

theorem split461 : Pairs 461 ∧ Split6 461 :=
  ⟨fun c hr hb => MailletSplitN461.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN461.split24 c h6 hr hb⟩

end SplitOneN461

#print axioms SplitOneN461.split461
