import hodge.SplitUpTo227
import hodge.MailletSplitN557

/-
  hodge/SplitOneN557.lean — T41 (goals G529b, G526b at p = 557): the statement of hodge/SplitUpTo227 at p = 557,
  from the negacyclic Maillet certificate hodge/MailletSplitN557.
  Lean 4 core.
-/

namespace SplitOneN557
open SplitUpTo227

theorem split557 : Pairs 557 ∧ Split6 557 :=
  ⟨fun c hr hb => MailletSplitN557.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN557.split24 c h6 hr hb⟩

end SplitOneN557

#print axioms SplitOneN557.split557
