import hodge.SplitUpTo227
import hodge.MailletSplitN881

/-
  hodge/SplitOneN881.lean — T41 (goals G529b, G526b at p = 881): the statement of hodge/SplitUpTo227 at p = 881,
  from the negacyclic Maillet certificate hodge/MailletSplitN881.
  Lean 4 core.
-/

namespace SplitOneN881
open SplitUpTo227

theorem split881 : Pairs 881 ∧ Split6 881 :=
  ⟨fun c hr hb => MailletSplitN881.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN881.split24 c h6 hr hb⟩

end SplitOneN881

#print axioms SplitOneN881.split881
