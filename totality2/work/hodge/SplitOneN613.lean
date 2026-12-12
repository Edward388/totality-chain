import hodge.SplitUpTo227
import hodge.MailletSplitN613

/-
  hodge/SplitOneN613.lean — T41 (goals G529b, G526b at p = 613): the statement of hodge/SplitUpTo227 at p = 613,
  from the negacyclic Maillet certificate hodge/MailletSplitN613.
  Lean 4 core.
-/

namespace SplitOneN613
open SplitUpTo227

theorem split613 : Pairs 613 ∧ Split6 613 :=
  ⟨fun c hr hb => MailletSplitN613.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN613.split24 c h6 hr hb⟩

end SplitOneN613

#print axioms SplitOneN613.split613
