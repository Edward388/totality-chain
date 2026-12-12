import hodge.SplitUpTo227
import hodge.MailletSplitN811

/-
  hodge/SplitOneN811.lean — T41 (goals G529b, G526b at p = 811): the statement of hodge/SplitUpTo227 at p = 811,
  from the negacyclic Maillet certificate hodge/MailletSplitN811.
  Lean 4 core.
-/

namespace SplitOneN811
open SplitUpTo227

theorem split811 : Pairs 811 ∧ Split6 811 :=
  ⟨fun c hr hb => MailletSplitN811.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN811.split24 c h6 hr hb⟩

end SplitOneN811

#print axioms SplitOneN811.split811
