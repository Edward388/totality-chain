import hodge.SplitUpTo227
import hodge.MailletSplitN577

/-
  hodge/SplitOneN577.lean — T41 (goals G529b, G526b at p = 577): the statement of hodge/SplitUpTo227 at p = 577,
  from the negacyclic Maillet certificate hodge/MailletSplitN577.
  Lean 4 core.
-/

namespace SplitOneN577
open SplitUpTo227

theorem split577 : Pairs 577 ∧ Split6 577 :=
  ⟨fun c hr hb => MailletSplitN577.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN577.split24 c h6 hr hb⟩

end SplitOneN577

#print axioms SplitOneN577.split577
