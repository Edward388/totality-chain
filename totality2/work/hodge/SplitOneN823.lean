import hodge.SplitUpTo227
import hodge.MailletSplitN823

/-
  hodge/SplitOneN823.lean — T41 (goals G529b, G526b at p = 823): the statement of hodge/SplitUpTo227 at p = 823,
  from the negacyclic Maillet certificate hodge/MailletSplitN823.
  Lean 4 core.
-/

namespace SplitOneN823
open SplitUpTo227

theorem split823 : Pairs 823 ∧ Split6 823 :=
  ⟨fun c hr hb => MailletSplitN823.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN823.split24 c h6 hr hb⟩

end SplitOneN823

#print axioms SplitOneN823.split823
