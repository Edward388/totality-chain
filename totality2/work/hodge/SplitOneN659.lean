import hodge.SplitUpTo227
import hodge.MailletSplitN659

/-
  hodge/SplitOneN659.lean — T41 (goals G529b, G526b at p = 659): the statement of hodge/SplitUpTo227 at p = 659,
  from the negacyclic Maillet certificate hodge/MailletSplitN659.
  Lean 4 core.
-/

namespace SplitOneN659
open SplitUpTo227

theorem split659 : Pairs 659 ∧ Split6 659 :=
  ⟨fun c hr hb => MailletSplitN659.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN659.split24 c h6 hr hb⟩

end SplitOneN659

#print axioms SplitOneN659.split659
