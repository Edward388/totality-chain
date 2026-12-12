import hodge.SplitUpTo227
import hodge.MailletSplitN857

/-
  hodge/SplitOneN857.lean — T41 (goals G529b, G526b at p = 857): the statement of hodge/SplitUpTo227 at p = 857,
  from the negacyclic Maillet certificate hodge/MailletSplitN857.
  Lean 4 core.
-/

namespace SplitOneN857
open SplitUpTo227

theorem split857 : Pairs 857 ∧ Split6 857 :=
  ⟨fun c hr hb => MailletSplitN857.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN857.split24 c h6 hr hb⟩

end SplitOneN857

#print axioms SplitOneN857.split857
