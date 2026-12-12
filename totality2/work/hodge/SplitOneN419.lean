import hodge.SplitUpTo227
import hodge.MailletSplitN419

/-
  hodge/SplitOneN419.lean — T41 (goals G529b, G526b at p = 419): the statement of hodge/SplitUpTo227 at p = 419,
  from the negacyclic Maillet certificate hodge/MailletSplitN419.
  Lean 4 core.
-/

namespace SplitOneN419
open SplitUpTo227

theorem split419 : Pairs 419 ∧ Split6 419 :=
  ⟨fun c hr hb => MailletSplitN419.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN419.split24 c h6 hr hb⟩

end SplitOneN419

#print axioms SplitOneN419.split419
