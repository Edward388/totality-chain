import hodge.SplitUpTo227
import hodge.MailletSplitN691

/-
  hodge/SplitOneN691.lean — T41 (goals G529b, G526b at p = 691): the statement of hodge/SplitUpTo227 at p = 691,
  from the negacyclic Maillet certificate hodge/MailletSplitN691.
  Lean 4 core.
-/

namespace SplitOneN691
open SplitUpTo227

theorem split691 : Pairs 691 ∧ Split6 691 :=
  ⟨fun c hr hb => MailletSplitN691.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN691.split24 c h6 hr hb⟩

end SplitOneN691

#print axioms SplitOneN691.split691
