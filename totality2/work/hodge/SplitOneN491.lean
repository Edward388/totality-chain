import hodge.SplitUpTo227
import hodge.MailletSplitN491

/-
  hodge/SplitOneN491.lean — T41 (goals G529b, G526b at p = 491): the statement of hodge/SplitUpTo227 at p = 491,
  from the negacyclic Maillet certificate hodge/MailletSplitN491.
  Lean 4 core.
-/

namespace SplitOneN491
open SplitUpTo227

theorem split491 : Pairs 491 ∧ Split6 491 :=
  ⟨fun c hr hb => MailletSplitN491.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN491.split24 c h6 hr hb⟩

end SplitOneN491

#print axioms SplitOneN491.split491
