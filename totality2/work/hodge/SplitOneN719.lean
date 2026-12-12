import hodge.SplitUpTo227
import hodge.MailletSplitN719

/-
  hodge/SplitOneN719.lean — T41 (goals G529b, G526b at p = 719): the statement of hodge/SplitUpTo227 at p = 719,
  from the negacyclic Maillet certificate hodge/MailletSplitN719.
  Lean 4 core.
-/

namespace SplitOneN719
open SplitUpTo227

theorem split719 : Pairs 719 ∧ Split6 719 :=
  ⟨fun c hr hb => MailletSplitN719.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN719.split24 c h6 hr hb⟩

end SplitOneN719

#print axioms SplitOneN719.split719
