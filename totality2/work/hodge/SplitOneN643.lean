import hodge.SplitUpTo227
import hodge.MailletSplitN643

/-
  hodge/SplitOneN643.lean — T41 (goals G529b, G526b at p = 643): the statement of hodge/SplitUpTo227 at p = 643,
  from the negacyclic Maillet certificate hodge/MailletSplitN643.
  Lean 4 core.
-/

namespace SplitOneN643
open SplitUpTo227

theorem split643 : Pairs 643 ∧ Split6 643 :=
  ⟨fun c hr hb => MailletSplitN643.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN643.split24 c h6 hr hb⟩

end SplitOneN643

#print axioms SplitOneN643.split643
