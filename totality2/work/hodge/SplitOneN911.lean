import hodge.SplitUpTo227
import hodge.MailletSplitN911

/-
  hodge/SplitOneN911.lean — T41 (goals G529b, G526b at p = 911): the statement of hodge/SplitUpTo227 at p = 911,
  from the negacyclic Maillet certificate hodge/MailletSplitN911.
  Lean 4 core.
-/

namespace SplitOneN911
open SplitUpTo227

theorem split911 : Pairs 911 ∧ Split6 911 :=
  ⟨fun c hr hb => MailletSplitN911.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN911.split24 c h6 hr hb⟩

end SplitOneN911

#print axioms SplitOneN911.split911
