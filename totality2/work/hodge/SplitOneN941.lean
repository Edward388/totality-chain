import hodge.SplitUpTo227
import hodge.MailletSplitN941

/-
  hodge/SplitOneN941.lean — T41 (goals G529b, G526b at p = 941): the statement of hodge/SplitUpTo227 at p = 941,
  from the negacyclic Maillet certificate hodge/MailletSplitN941.
  Lean 4 core.
-/

namespace SplitOneN941
open SplitUpTo227

theorem split941 : Pairs 941 ∧ Split6 941 :=
  ⟨fun c hr hb => MailletSplitN941.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN941.split24 c h6 hr hb⟩

end SplitOneN941

#print axioms SplitOneN941.split941
