import hodge.SplitUpTo227
import hodge.MailletSplitN887

/-
  hodge/SplitOneN887.lean — T41 (goals G529b, G526b at p = 887): the statement of hodge/SplitUpTo227 at p = 887,
  from the negacyclic Maillet certificate hodge/MailletSplitN887.
  Lean 4 core.
-/

namespace SplitOneN887
open SplitUpTo227

theorem split887 : Pairs 887 ∧ Split6 887 :=
  ⟨fun c hr hb => MailletSplitN887.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN887.split24 c h6 hr hb⟩

end SplitOneN887

#print axioms SplitOneN887.split887
