import hodge.SplitUpTo227
import hodge.MailletSplitN593

/-
  hodge/SplitOneN593.lean — T41 (goals G529b, G526b at p = 593): the statement of hodge/SplitUpTo227 at p = 593,
  from the negacyclic Maillet certificate hodge/MailletSplitN593.
  Lean 4 core.
-/

namespace SplitOneN593
open SplitUpTo227

theorem split593 : Pairs 593 ∧ Split6 593 :=
  ⟨fun c hr hb => MailletSplitN593.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN593.split24 c h6 hr hb⟩

end SplitOneN593

#print axioms SplitOneN593.split593
