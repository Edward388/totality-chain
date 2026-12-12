import hodge.SplitUpTo227
import hodge.MailletSplitN503

/-
  hodge/SplitOneN503.lean — T41 (goals G529b, G526b at p = 503): the statement of hodge/SplitUpTo227 at p = 503,
  from the negacyclic Maillet certificate hodge/MailletSplitN503.
  Lean 4 core.
-/

namespace SplitOneN503
open SplitUpTo227

theorem split503 : Pairs 503 ∧ Split6 503 :=
  ⟨fun c hr hb => MailletSplitN503.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN503.split24 c h6 hr hb⟩

end SplitOneN503

#print axioms SplitOneN503.split503
