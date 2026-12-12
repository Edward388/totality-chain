import hodge.SplitUpTo227
import hodge.MailletSplitN509

/-
  hodge/SplitOneN509.lean — T41 (goals G529b, G526b at p = 509): the statement of hodge/SplitUpTo227 at p = 509,
  from the negacyclic Maillet certificate hodge/MailletSplitN509.
  Lean 4 core.
-/

namespace SplitOneN509
open SplitUpTo227

theorem split509 : Pairs 509 ∧ Split6 509 :=
  ⟨fun c hr hb => MailletSplitN509.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN509.split24 c h6 hr hb⟩

end SplitOneN509

#print axioms SplitOneN509.split509
