import hodge.SplitUpTo227
import hodge.MailletSplitN977

/-
  hodge/SplitOneN977.lean — T41 (goals G529b, G526b at p = 977): the statement of hodge/SplitUpTo227 at p = 977,
  from the negacyclic Maillet certificate hodge/MailletSplitN977.
  Lean 4 core.
-/

namespace SplitOneN977
open SplitUpTo227

theorem split977 : Pairs 977 ∧ Split6 977 :=
  ⟨fun c hr hb => MailletSplitN977.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN977.split24 c h6 hr hb⟩

end SplitOneN977

#print axioms SplitOneN977.split977
