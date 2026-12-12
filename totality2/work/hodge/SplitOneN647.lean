import hodge.SplitUpTo227
import hodge.MailletSplitN647

/-
  hodge/SplitOneN647.lean — T41 (goals G529b, G526b at p = 647): the statement of hodge/SplitUpTo227 at p = 647,
  from the negacyclic Maillet certificate hodge/MailletSplitN647.
  Lean 4 core.
-/

namespace SplitOneN647
open SplitUpTo227

theorem split647 : Pairs 647 ∧ Split6 647 :=
  ⟨fun c hr hb => MailletSplitN647.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN647.split24 c h6 hr hb⟩

end SplitOneN647

#print axioms SplitOneN647.split647
