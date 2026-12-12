import hodge.SplitUpTo227
import hodge.MailletSplitN521

/-
  hodge/SplitOneN521.lean — T41 (goals G529b, G526b at p = 521): the statement of hodge/SplitUpTo227 at p = 521,
  from the negacyclic Maillet certificate hodge/MailletSplitN521.
  Lean 4 core.
-/

namespace SplitOneN521
open SplitUpTo227

theorem split521 : Pairs 521 ∧ Split6 521 :=
  ⟨fun c hr hb => MailletSplitN521.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN521.split24 c h6 hr hb⟩

end SplitOneN521

#print axioms SplitOneN521.split521
