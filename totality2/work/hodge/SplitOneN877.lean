import hodge.SplitUpTo227
import hodge.MailletSplitN877

/-
  hodge/SplitOneN877.lean — T41 (goals G529b, G526b at p = 877): the statement of hodge/SplitUpTo227 at p = 877,
  from the negacyclic Maillet certificate hodge/MailletSplitN877.
  Lean 4 core.
-/

namespace SplitOneN877
open SplitUpTo227

theorem split877 : Pairs 877 ∧ Split6 877 :=
  ⟨fun c hr hb => MailletSplitN877.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN877.split24 c h6 hr hb⟩

end SplitOneN877

#print axioms SplitOneN877.split877
