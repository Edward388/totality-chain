import hodge.SplitUpTo227
import hodge.MailletSplitN751

/-
  hodge/SplitOneN751.lean — T41 (goals G529b, G526b at p = 751): the statement of hodge/SplitUpTo227 at p = 751,
  from the negacyclic Maillet certificate hodge/MailletSplitN751.
  Lean 4 core.
-/

namespace SplitOneN751
open SplitUpTo227

theorem split751 : Pairs 751 ∧ Split6 751 :=
  ⟨fun c hr hb => MailletSplitN751.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN751.split24 c h6 hr hb⟩

end SplitOneN751

#print axioms SplitOneN751.split751
