import hodge.SplitUpTo227
import hodge.MailletSplitN757

/-
  hodge/SplitOneN757.lean — T41 (goals G529b, G526b at p = 757): the statement of hodge/SplitUpTo227 at p = 757,
  from the negacyclic Maillet certificate hodge/MailletSplitN757.
  Lean 4 core.
-/

namespace SplitOneN757
open SplitUpTo227

theorem split757 : Pairs 757 ∧ Split6 757 :=
  ⟨fun c hr hb => MailletSplitN757.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN757.split24 c h6 hr hb⟩

end SplitOneN757

#print axioms SplitOneN757.split757
