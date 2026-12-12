import hodge.SplitUpTo227
import hodge.MailletSplitN953

/-
  hodge/SplitOneN953.lean — T41 (goals G529b, G526b at p = 953): the statement of hodge/SplitUpTo227 at p = 953,
  from the negacyclic Maillet certificate hodge/MailletSplitN953.
  Lean 4 core.
-/

namespace SplitOneN953
open SplitUpTo227

theorem split953 : Pairs 953 ∧ Split6 953 :=
  ⟨fun c hr hb => MailletSplitN953.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN953.split24 c h6 hr hb⟩

end SplitOneN953

#print axioms SplitOneN953.split953
