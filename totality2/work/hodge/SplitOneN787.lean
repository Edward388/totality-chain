import hodge.SplitUpTo227
import hodge.MailletSplitN787

/-
  hodge/SplitOneN787.lean — T41 (goals G529b, G526b at p = 787): the statement of hodge/SplitUpTo227 at p = 787,
  from the negacyclic Maillet certificate hodge/MailletSplitN787.
  Lean 4 core.
-/

namespace SplitOneN787
open SplitUpTo227

theorem split787 : Pairs 787 ∧ Split6 787 :=
  ⟨fun c hr hb => MailletSplitN787.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN787.split24 c h6 hr hb⟩

end SplitOneN787

#print axioms SplitOneN787.split787
