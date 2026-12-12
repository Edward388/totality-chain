import hodge.SplitUpTo227
import hodge.MailletSplitN607

/-
  hodge/SplitOneN607.lean — T41 (goals G529b, G526b at p = 607): the statement of hodge/SplitUpTo227 at p = 607,
  from the negacyclic Maillet certificate hodge/MailletSplitN607.
  Lean 4 core.
-/

namespace SplitOneN607
open SplitUpTo227

theorem split607 : Pairs 607 ∧ Split6 607 :=
  ⟨fun c hr hb => MailletSplitN607.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN607.split24 c h6 hr hb⟩

end SplitOneN607

#print axioms SplitOneN607.split607
