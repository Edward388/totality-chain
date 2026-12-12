import hodge.SplitUpTo227
import hodge.MailletSplitN883

/-
  hodge/SplitOneN883.lean — T41 (goals G529b, G526b at p = 883): the statement of hodge/SplitUpTo227 at p = 883,
  from the negacyclic Maillet certificate hodge/MailletSplitN883.
  Lean 4 core.
-/

namespace SplitOneN883
open SplitUpTo227

theorem split883 : Pairs 883 ∧ Split6 883 :=
  ⟨fun c hr hb => MailletSplitN883.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN883.split24 c h6 hr hb⟩

end SplitOneN883

#print axioms SplitOneN883.split883
