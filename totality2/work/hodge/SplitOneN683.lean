import hodge.SplitUpTo227
import hodge.MailletSplitN683

/-
  hodge/SplitOneN683.lean — T41 (goals G529b, G526b at p = 683): the statement of hodge/SplitUpTo227 at p = 683,
  from the negacyclic Maillet certificate hodge/MailletSplitN683.
  Lean 4 core.
-/

namespace SplitOneN683
open SplitUpTo227

theorem split683 : Pairs 683 ∧ Split6 683 :=
  ⟨fun c hr hb => MailletSplitN683.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN683.split24 c h6 hr hb⟩

end SplitOneN683

#print axioms SplitOneN683.split683
