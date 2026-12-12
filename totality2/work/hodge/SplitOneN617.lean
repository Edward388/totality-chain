import hodge.SplitUpTo227
import hodge.MailletSplitN617

/-
  hodge/SplitOneN617.lean — T41 (goals G529b, G526b at p = 617): the statement of hodge/SplitUpTo227 at p = 617,
  from the negacyclic Maillet certificate hodge/MailletSplitN617.
  Lean 4 core.
-/

namespace SplitOneN617
open SplitUpTo227

theorem split617 : Pairs 617 ∧ Split6 617 :=
  ⟨fun c hr hb => MailletSplitN617.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN617.split24 c h6 hr hb⟩

end SplitOneN617

#print axioms SplitOneN617.split617
