import hodge.SplitUpTo227
import hodge.MailletSplitN929

/-
  hodge/SplitOneN929.lean — T41 (goals G529b, G526b at p = 929): the statement of hodge/SplitUpTo227 at p = 929,
  from the negacyclic Maillet certificate hodge/MailletSplitN929.
  Lean 4 core.
-/

namespace SplitOneN929
open SplitUpTo227

theorem split929 : Pairs 929 ∧ Split6 929 :=
  ⟨fun c hr hb => MailletSplitN929.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN929.split24 c h6 hr hb⟩

end SplitOneN929

#print axioms SplitOneN929.split929
