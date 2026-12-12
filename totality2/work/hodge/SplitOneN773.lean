import hodge.SplitUpTo227
import hodge.MailletSplitN773

/-
  hodge/SplitOneN773.lean — T41 (goals G529b, G526b at p = 773): the statement of hodge/SplitUpTo227 at p = 773,
  from the negacyclic Maillet certificate hodge/MailletSplitN773.
  Lean 4 core.
-/

namespace SplitOneN773
open SplitUpTo227

theorem split773 : Pairs 773 ∧ Split6 773 :=
  ⟨fun c hr hb => MailletSplitN773.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN773.split24 c h6 hr hb⟩

end SplitOneN773

#print axioms SplitOneN773.split773
