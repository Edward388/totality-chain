import hodge.SplitUpTo227
import hodge.MailletSplitN739

/-
  hodge/SplitOneN739.lean — T41 (goals G529b, G526b at p = 739): the statement of hodge/SplitUpTo227 at p = 739,
  from the negacyclic Maillet certificate hodge/MailletSplitN739.
  Lean 4 core.
-/

namespace SplitOneN739
open SplitUpTo227

theorem split739 : Pairs 739 ∧ Split6 739 :=
  ⟨fun c hr hb => MailletSplitN739.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN739.split24 c h6 hr hb⟩

end SplitOneN739

#print axioms SplitOneN739.split739
