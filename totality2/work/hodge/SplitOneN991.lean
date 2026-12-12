import hodge.SplitUpTo227
import hodge.MailletSplitN991

/-
  hodge/SplitOneN991.lean — T41 (goals G529b, G526b at p = 991): the statement of hodge/SplitUpTo227 at p = 991,
  from the negacyclic Maillet certificate hodge/MailletSplitN991.
  Lean 4 core.
-/

namespace SplitOneN991
open SplitUpTo227

theorem split991 : Pairs 991 ∧ Split6 991 :=
  ⟨fun c hr hb => MailletSplitN991.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN991.split24 c h6 hr hb⟩

end SplitOneN991

#print axioms SplitOneN991.split991
