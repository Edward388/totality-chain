import hodge.SplitUpTo227
import hodge.MailletSplitN673

/-
  hodge/SplitOneN673.lean — T41 (goals G529b, G526b at p = 673): the statement of hodge/SplitUpTo227 at p = 673,
  from the negacyclic Maillet certificate hodge/MailletSplitN673.
  Lean 4 core.
-/

namespace SplitOneN673
open SplitUpTo227

theorem split673 : Pairs 673 ∧ Split6 673 :=
  ⟨fun c hr hb => MailletSplitN673.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN673.split24 c h6 hr hb⟩

end SplitOneN673

#print axioms SplitOneN673.split673
