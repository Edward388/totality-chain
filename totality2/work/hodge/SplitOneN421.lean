import hodge.SplitUpTo227
import hodge.MailletSplitN421

/-
  hodge/SplitOneN421.lean — T41 (goals G529b, G526b at p = 421): the statement of hodge/SplitUpTo227 at p = 421,
  from the negacyclic Maillet certificate hodge/MailletSplitN421.
  Lean 4 core.
-/

namespace SplitOneN421
open SplitUpTo227

theorem split421 : Pairs 421 ∧ Split6 421 :=
  ⟨fun c hr hb => MailletSplitN421.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN421.split24 c h6 hr hb⟩

end SplitOneN421

#print axioms SplitOneN421.split421
