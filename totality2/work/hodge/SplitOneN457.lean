import hodge.SplitUpTo227
import hodge.MailletSplitN457

/-
  hodge/SplitOneN457.lean — T41 (goals G529b, G526b at p = 457): the statement of hodge/SplitUpTo227 at p = 457,
  from the negacyclic Maillet certificate hodge/MailletSplitN457.
  Lean 4 core.
-/

namespace SplitOneN457
open SplitUpTo227

theorem split457 : Pairs 457 ∧ Split6 457 :=
  ⟨fun c hr hb => MailletSplitN457.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN457.split24 c h6 hr hb⟩

end SplitOneN457

#print axioms SplitOneN457.split457
