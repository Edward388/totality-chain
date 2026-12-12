import hodge.SplitUpTo227
import hodge.MailletSplitN863

/-
  hodge/SplitOneN863.lean — T41 (goals G529b, G526b at p = 863): the statement of hodge/SplitUpTo227 at p = 863,
  from the negacyclic Maillet certificate hodge/MailletSplitN863.
  Lean 4 core.
-/

namespace SplitOneN863
open SplitUpTo227

theorem split863 : Pairs 863 ∧ Split6 863 :=
  ⟨fun c hr hb => MailletSplitN863.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN863.split24 c h6 hr hb⟩

end SplitOneN863

#print axioms SplitOneN863.split863
