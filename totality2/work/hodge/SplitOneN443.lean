import hodge.SplitUpTo227
import hodge.MailletSplitN443

/-
  hodge/SplitOneN443.lean — T41 (goals G529b, G526b at p = 443): the statement of hodge/SplitUpTo227 at p = 443,
  from the negacyclic Maillet certificate hodge/MailletSplitN443.
  Lean 4 core.
-/

namespace SplitOneN443
open SplitUpTo227

theorem split443 : Pairs 443 ∧ Split6 443 :=
  ⟨fun c hr hb => MailletSplitN443.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN443.split24 c h6 hr hb⟩

end SplitOneN443

#print axioms SplitOneN443.split443
