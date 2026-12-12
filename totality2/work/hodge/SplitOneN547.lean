import hodge.SplitUpTo227
import hodge.MailletSplitN547

/-
  hodge/SplitOneN547.lean — T41 (goals G529b, G526b at p = 547): the statement of hodge/SplitUpTo227 at p = 547,
  from the negacyclic Maillet certificate hodge/MailletSplitN547.
  Lean 4 core.
-/

namespace SplitOneN547
open SplitUpTo227

theorem split547 : Pairs 547 ∧ Split6 547 :=
  ⟨fun c hr hb => MailletSplitN547.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN547.split24 c h6 hr hb⟩

end SplitOneN547

#print axioms SplitOneN547.split547
