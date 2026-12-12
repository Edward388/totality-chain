import hodge.SplitUpTo227
import hodge.MailletSplitN859

/-
  hodge/SplitOneN859.lean — T41 (goals G529b, G526b at p = 859): the statement of hodge/SplitUpTo227 at p = 859,
  from the negacyclic Maillet certificate hodge/MailletSplitN859.
  Lean 4 core.
-/

namespace SplitOneN859
open SplitUpTo227

theorem split859 : Pairs 859 ∧ Split6 859 :=
  ⟨fun c hr hb => MailletSplitN859.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN859.split24 c h6 hr hb⟩

end SplitOneN859

#print axioms SplitOneN859.split859
