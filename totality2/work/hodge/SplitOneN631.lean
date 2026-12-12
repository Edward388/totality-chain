import hodge.SplitUpTo227
import hodge.MailletSplitN631

/-
  hodge/SplitOneN631.lean — T41 (goals G529b, G526b at p = 631): the statement of hodge/SplitUpTo227 at p = 631,
  from the negacyclic Maillet certificate hodge/MailletSplitN631.
  Lean 4 core.
-/

namespace SplitOneN631
open SplitUpTo227

theorem split631 : Pairs 631 ∧ Split6 631 :=
  ⟨fun c hr hb => MailletSplitN631.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN631.split24 c h6 hr hb⟩

end SplitOneN631

#print axioms SplitOneN631.split631
