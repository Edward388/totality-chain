import hodge.SplitUpTo227
import hodge.MailletSplitN409

/-
  hodge/SplitOneN409.lean — T41 (goals G529b, G526b at p = 409): the statement of hodge/SplitUpTo227 at p = 409,
  from the negacyclic Maillet certificate hodge/MailletSplitN409.
  Lean 4 core.
-/

namespace SplitOneN409
open SplitUpTo227

theorem split409 : Pairs 409 ∧ Split6 409 :=
  ⟨fun c hr hb => MailletSplitN409.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN409.split24 c h6 hr hb⟩

end SplitOneN409

#print axioms SplitOneN409.split409
