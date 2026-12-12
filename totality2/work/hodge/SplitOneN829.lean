import hodge.SplitUpTo227
import hodge.MailletSplitN829

/-
  hodge/SplitOneN829.lean — T41 (goals G529b, G526b at p = 829): the statement of hodge/SplitUpTo227 at p = 829,
  from the negacyclic Maillet certificate hodge/MailletSplitN829.
  Lean 4 core.
-/

namespace SplitOneN829
open SplitUpTo227

theorem split829 : Pairs 829 ∧ Split6 829 :=
  ⟨fun c hr hb => MailletSplitN829.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN829.split24 c h6 hr hb⟩

end SplitOneN829

#print axioms SplitOneN829.split829
