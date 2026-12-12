import hodge.SplitUpTo227
import hodge.MailletSplitN601

/-
  hodge/SplitOneN601.lean — T41 (goals G529b, G526b at p = 601): the statement of hodge/SplitUpTo227 at p = 601,
  from the negacyclic Maillet certificate hodge/MailletSplitN601.
  Lean 4 core.
-/

namespace SplitOneN601
open SplitUpTo227

theorem split601 : Pairs 601 ∧ Split6 601 :=
  ⟨fun c hr hb => MailletSplitN601.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN601.split24 c h6 hr hb⟩

end SplitOneN601

#print axioms SplitOneN601.split601
