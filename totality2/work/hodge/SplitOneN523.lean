import hodge.SplitUpTo227
import hodge.MailletSplitN523

/-
  hodge/SplitOneN523.lean — T41 (goals G529b, G526b at p = 523): the statement of hodge/SplitUpTo227 at p = 523,
  from the negacyclic Maillet certificate hodge/MailletSplitN523.
  Lean 4 core.
-/

namespace SplitOneN523
open SplitUpTo227

theorem split523 : Pairs 523 ∧ Split6 523 :=
  ⟨fun c hr hb => MailletSplitN523.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN523.split24 c h6 hr hb⟩

end SplitOneN523

#print axioms SplitOneN523.split523
