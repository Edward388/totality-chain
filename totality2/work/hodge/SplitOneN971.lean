import hodge.SplitUpTo227
import hodge.MailletSplitN971

/-
  hodge/SplitOneN971.lean — T41 (goals G529b, G526b at p = 971): the statement of hodge/SplitUpTo227 at p = 971,
  from the negacyclic Maillet certificate hodge/MailletSplitN971.
  Lean 4 core.
-/

namespace SplitOneN971
open SplitUpTo227

theorem split971 : Pairs 971 ∧ Split6 971 :=
  ⟨fun c hr hb => MailletSplitN971.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN971.split24 c h6 hr hb⟩

end SplitOneN971

#print axioms SplitOneN971.split971
