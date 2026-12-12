import hodge.SplitUpTo227
import hodge.MailletSplitN919

/-
  hodge/SplitOneN919.lean — T41 (goals G529b, G526b at p = 919): the statement of hodge/SplitUpTo227 at p = 919,
  from the negacyclic Maillet certificate hodge/MailletSplitN919.
  Lean 4 core.
-/

namespace SplitOneN919
open SplitUpTo227

theorem split919 : Pairs 919 ∧ Split6 919 :=
  ⟨fun c hr hb => MailletSplitN919.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN919.split24 c h6 hr hb⟩

end SplitOneN919

#print axioms SplitOneN919.split919
