import hodge.SplitUpTo227
import hodge.MailletSplitN449

/-
  hodge/SplitOneN449.lean — T41 (goals G529b, G526b at p = 449): the statement of hodge/SplitUpTo227 at p = 449,
  from the negacyclic Maillet certificate hodge/MailletSplitN449.
  Lean 4 core.
-/

namespace SplitOneN449
open SplitUpTo227

theorem split449 : Pairs 449 ∧ Split6 449 :=
  ⟨fun c hr hb => MailletSplitN449.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN449.split24 c h6 hr hb⟩

end SplitOneN449

#print axioms SplitOneN449.split449
