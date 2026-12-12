import hodge.SplitUpTo227
import hodge.MailletSplitN733

/-
  hodge/SplitOneN733.lean — T41 (goals G529b, G526b at p = 733): the statement of hodge/SplitUpTo227 at p = 733,
  from the negacyclic Maillet certificate hodge/MailletSplitN733.
  Lean 4 core.
-/

namespace SplitOneN733
open SplitUpTo227

theorem split733 : Pairs 733 ∧ Split6 733 :=
  ⟨fun c hr hb => MailletSplitN733.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN733.split24 c h6 hr hb⟩

end SplitOneN733

#print axioms SplitOneN733.split733
