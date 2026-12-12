import hodge.SplitUpTo227
import hodge.MailletSplitN727

/-
  hodge/SplitOneN727.lean — T41 (goals G529b, G526b at p = 727): the statement of hodge/SplitUpTo227 at p = 727,
  from the negacyclic Maillet certificate hodge/MailletSplitN727.
  Lean 4 core.
-/

namespace SplitOneN727
open SplitUpTo227

theorem split727 : Pairs 727 ∧ Split6 727 :=
  ⟨fun c hr hb => MailletSplitN727.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN727.split24 c h6 hr hb⟩

end SplitOneN727

#print axioms SplitOneN727.split727
