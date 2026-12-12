import hodge.SplitUpTo227
import hodge.MailletSplitN967

/-
  hodge/SplitOneN967.lean — T41 (goals G529b, G526b at p = 967): the statement of hodge/SplitUpTo227 at p = 967,
  from the negacyclic Maillet certificate hodge/MailletSplitN967.
  Lean 4 core.
-/

namespace SplitOneN967
open SplitUpTo227

theorem split967 : Pairs 967 ∧ Split6 967 :=
  ⟨fun c hr hb => MailletSplitN967.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN967.split24 c h6 hr hb⟩

end SplitOneN967

#print axioms SplitOneN967.split967
