import hodge.SplitUpTo227
import hodge.MailletSplitN653

/-
  hodge/SplitOneN653.lean — T41 (goals G529b, G526b at p = 653): the statement of hodge/SplitUpTo227 at p = 653,
  from the negacyclic Maillet certificate hodge/MailletSplitN653.
  Lean 4 core.
-/

namespace SplitOneN653
open SplitUpTo227

theorem split653 : Pairs 653 ∧ Split6 653 :=
  ⟨fun c hr hb => MailletSplitN653.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN653.split24 c h6 hr hb⟩

end SplitOneN653

#print axioms SplitOneN653.split653
