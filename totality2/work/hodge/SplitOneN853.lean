import hodge.SplitUpTo227
import hodge.MailletSplitN853

/-
  hodge/SplitOneN853.lean — T41 (goals G529b, G526b at p = 853): the statement of hodge/SplitUpTo227 at p = 853,
  from the negacyclic Maillet certificate hodge/MailletSplitN853.
  Lean 4 core.
-/

namespace SplitOneN853
open SplitUpTo227

theorem split853 : Pairs 853 ∧ Split6 853 :=
  ⟨fun c hr hb => MailletSplitN853.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN853.split24 c h6 hr hb⟩

end SplitOneN853

#print axioms SplitOneN853.split853
