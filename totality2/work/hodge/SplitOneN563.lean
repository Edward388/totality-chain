import hodge.SplitUpTo227
import hodge.MailletSplitN563

/-
  hodge/SplitOneN563.lean — T41 (goals G529b, G526b at p = 563): the statement of hodge/SplitUpTo227 at p = 563,
  from the negacyclic Maillet certificate hodge/MailletSplitN563.
  Lean 4 core.
-/

namespace SplitOneN563
open SplitUpTo227

theorem split563 : Pairs 563 ∧ Split6 563 :=
  ⟨fun c hr hb => MailletSplitN563.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN563.split24 c h6 hr hb⟩

end SplitOneN563

#print axioms SplitOneN563.split563
