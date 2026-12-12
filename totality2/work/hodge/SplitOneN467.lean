import hodge.SplitUpTo227
import hodge.MailletSplitN467

/-
  hodge/SplitOneN467.lean — T41 (goals G529b, G526b at p = 467): the statement of hodge/SplitUpTo227 at p = 467,
  from the negacyclic Maillet certificate hodge/MailletSplitN467.
  Lean 4 core.
-/

namespace SplitOneN467
open SplitUpTo227

theorem split467 : Pairs 467 ∧ Split6 467 :=
  ⟨fun c hr hb => MailletSplitN467.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN467.split24 c h6 hr hb⟩

end SplitOneN467

#print axioms SplitOneN467.split467
