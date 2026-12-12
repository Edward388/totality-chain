import hodge.SplitUpTo227
import hodge.MailletSplitN433

/-
  hodge/SplitOneN433.lean — T41 (goals G529b, G526b at p = 433): the statement of hodge/SplitUpTo227 at p = 433,
  from the negacyclic Maillet certificate hodge/MailletSplitN433.
  Lean 4 core.
-/

namespace SplitOneN433
open SplitUpTo227

theorem split433 : Pairs 433 ∧ Split6 433 :=
  ⟨fun c hr hb => MailletSplitN433.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN433.split24 c h6 hr hb⟩

end SplitOneN433

#print axioms SplitOneN433.split433
