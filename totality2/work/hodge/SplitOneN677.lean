import hodge.SplitUpTo227
import hodge.MailletSplitN677

/-
  hodge/SplitOneN677.lean — T41 (goals G529b, G526b at p = 677): the statement of hodge/SplitUpTo227 at p = 677,
  from the negacyclic Maillet certificate hodge/MailletSplitN677.
  Lean 4 core.
-/

namespace SplitOneN677
open SplitUpTo227

theorem split677 : Pairs 677 ∧ Split6 677 :=
  ⟨fun c hr hb => MailletSplitN677.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN677.split24 c h6 hr hb⟩

end SplitOneN677

#print axioms SplitOneN677.split677
