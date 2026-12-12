import hodge.SplitUpTo227
import hodge.MailletSplitN499

/-
  hodge/SplitOneN499.lean — T41 (goals G529b, G526b at p = 499): the statement of hodge/SplitUpTo227 at p = 499,
  from the negacyclic Maillet certificate hodge/MailletSplitN499.
  Lean 4 core.
-/

namespace SplitOneN499
open SplitUpTo227

theorem split499 : Pairs 499 ∧ Split6 499 :=
  ⟨fun c hr hb => MailletSplitN499.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN499.split24 c h6 hr hb⟩

end SplitOneN499

#print axioms SplitOneN499.split499
