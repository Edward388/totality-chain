import hodge.SplitUpTo227
import hodge.MailletSplitN463

/-
  hodge/SplitOneN463.lean — T41 (goals G529b, G526b at p = 463): the statement of hodge/SplitUpTo227 at p = 463,
  from the negacyclic Maillet certificate hodge/MailletSplitN463.
  Lean 4 core.
-/

namespace SplitOneN463
open SplitUpTo227

theorem split463 : Pairs 463 ∧ Split6 463 :=
  ⟨fun c hr hb => MailletSplitN463.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN463.split24 c h6 hr hb⟩

end SplitOneN463

#print axioms SplitOneN463.split463
