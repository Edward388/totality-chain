import hodge.SplitUpTo227
import hodge.MailletSplitN809

/-
  hodge/SplitOneN809.lean — T41 (goals G529b, G526b at p = 809): the statement of hodge/SplitUpTo227 at p = 809,
  from the negacyclic Maillet certificate hodge/MailletSplitN809.
  Lean 4 core.
-/

namespace SplitOneN809
open SplitUpTo227

theorem split809 : Pairs 809 ∧ Split6 809 :=
  ⟨fun c hr hb => MailletSplitN809.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN809.split24 c h6 hr hb⟩

end SplitOneN809

#print axioms SplitOneN809.split809
