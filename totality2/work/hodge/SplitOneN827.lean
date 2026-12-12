import hodge.SplitUpTo227
import hodge.MailletSplitN827

/-
  hodge/SplitOneN827.lean — T41 (goals G529b, G526b at p = 827): the statement of hodge/SplitUpTo227 at p = 827,
  from the negacyclic Maillet certificate hodge/MailletSplitN827.
  Lean 4 core.
-/

namespace SplitOneN827
open SplitUpTo227

theorem split827 : Pairs 827 ∧ Split6 827 :=
  ⟨fun c hr hb => MailletSplitN827.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN827.split24 c h6 hr hb⟩

end SplitOneN827

#print axioms SplitOneN827.split827
