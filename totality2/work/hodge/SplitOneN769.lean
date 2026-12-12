import hodge.SplitUpTo227
import hodge.MailletSplitN769

/-
  hodge/SplitOneN769.lean — T41 (goals G529b, G526b at p = 769): the statement of hodge/SplitUpTo227 at p = 769,
  from the negacyclic Maillet certificate hodge/MailletSplitN769.
  Lean 4 core.
-/

namespace SplitOneN769
open SplitUpTo227

theorem split769 : Pairs 769 ∧ Split6 769 :=
  ⟨fun c hr hb => MailletSplitN769.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN769.split24 c h6 hr hb⟩

end SplitOneN769

#print axioms SplitOneN769.split769
