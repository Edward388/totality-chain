import hodge.SplitUpTo227
import hodge.MailletSplitN839

/-
  hodge/SplitOneN839.lean — T41 (goals G529b, G526b at p = 839): the statement of hodge/SplitUpTo227 at p = 839,
  from the negacyclic Maillet certificate hodge/MailletSplitN839.
  Lean 4 core.
-/

namespace SplitOneN839
open SplitUpTo227

theorem split839 : Pairs 839 ∧ Split6 839 :=
  ⟨fun c hr hb => MailletSplitN839.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN839.split24 c h6 hr hb⟩

end SplitOneN839

#print axioms SplitOneN839.split839
