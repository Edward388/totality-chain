import hodge.SplitUpTo227
import hodge.MailletSplitN701

/-
  hodge/SplitOneN701.lean — T41 (goals G529b, G526b at p = 701): the statement of hodge/SplitUpTo227 at p = 701,
  from the negacyclic Maillet certificate hodge/MailletSplitN701.
  Lean 4 core.
-/

namespace SplitOneN701
open SplitUpTo227

theorem split701 : Pairs 701 ∧ Split6 701 :=
  ⟨fun c hr hb => MailletSplitN701.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN701.split24 c h6 hr hb⟩

end SplitOneN701

#print axioms SplitOneN701.split701
