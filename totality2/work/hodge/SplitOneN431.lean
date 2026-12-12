import hodge.SplitUpTo227
import hodge.MailletSplitN431

/-
  hodge/SplitOneN431.lean — T41 (goals G529b, G526b at p = 431): the statement of hodge/SplitUpTo227 at p = 431,
  from the negacyclic Maillet certificate hodge/MailletSplitN431.
  Lean 4 core.
-/

namespace SplitOneN431
open SplitUpTo227

theorem split431 : Pairs 431 ∧ Split6 431 :=
  ⟨fun c hr hb => MailletSplitN431.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN431.split24 c h6 hr hb⟩

end SplitOneN431

#print axioms SplitOneN431.split431
