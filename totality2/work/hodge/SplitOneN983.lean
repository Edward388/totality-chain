import hodge.SplitUpTo227
import hodge.MailletSplitN983

/-
  hodge/SplitOneN983.lean — T41 (goals G529b, G526b at p = 983): the statement of hodge/SplitUpTo227 at p = 983,
  from the negacyclic Maillet certificate hodge/MailletSplitN983.
  Lean 4 core.
-/

namespace SplitOneN983
open SplitUpTo227

theorem split983 : Pairs 983 ∧ Split6 983 :=
  ⟨fun c hr hb => MailletSplitN983.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN983.split24 c h6 hr hb⟩

end SplitOneN983

#print axioms SplitOneN983.split983
