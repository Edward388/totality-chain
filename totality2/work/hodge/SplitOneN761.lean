import hodge.SplitUpTo227
import hodge.MailletSplitN761

/-
  hodge/SplitOneN761.lean — T41 (goals G529b, G526b at p = 761): the statement of hodge/SplitUpTo227 at p = 761,
  from the negacyclic Maillet certificate hodge/MailletSplitN761.
  Lean 4 core.
-/

namespace SplitOneN761
open SplitUpTo227

theorem split761 : Pairs 761 ∧ Split6 761 :=
  ⟨fun c hr hb => MailletSplitN761.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN761.split24 c h6 hr hb⟩

end SplitOneN761

#print axioms SplitOneN761.split761
