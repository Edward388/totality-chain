import hodge.SplitUpTo227
import hodge.MailletSplitN661

/-
  hodge/SplitOneN661.lean — T41 (goals G529b, G526b at p = 661): the statement of hodge/SplitUpTo227 at p = 661,
  from the negacyclic Maillet certificate hodge/MailletSplitN661.
  Lean 4 core.
-/

namespace SplitOneN661
open SplitUpTo227

theorem split661 : Pairs 661 ∧ Split6 661 :=
  ⟨fun c hr hb => MailletSplitN661.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN661.split24 c h6 hr hb⟩

end SplitOneN661

#print axioms SplitOneN661.split661
