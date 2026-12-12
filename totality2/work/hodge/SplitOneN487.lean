import hodge.SplitUpTo227
import hodge.MailletSplitN487

/-
  hodge/SplitOneN487.lean — T41 (goals G529b, G526b at p = 487): the statement of hodge/SplitUpTo227 at p = 487,
  from the negacyclic Maillet certificate hodge/MailletSplitN487.
  Lean 4 core.
-/

namespace SplitOneN487
open SplitUpTo227

theorem split487 : Pairs 487 ∧ Split6 487 :=
  ⟨fun c hr hb => MailletSplitN487.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN487.split24 c h6 hr hb⟩

end SplitOneN487

#print axioms SplitOneN487.split487
