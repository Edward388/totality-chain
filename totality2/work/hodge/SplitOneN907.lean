import hodge.SplitUpTo227
import hodge.MailletSplitN907

/-
  hodge/SplitOneN907.lean — T41 (goals G529b, G526b at p = 907): the statement of hodge/SplitUpTo227 at p = 907,
  from the negacyclic Maillet certificate hodge/MailletSplitN907.
  Lean 4 core.
-/

namespace SplitOneN907
open SplitUpTo227

theorem split907 : Pairs 907 ∧ Split6 907 :=
  ⟨fun c hr hb => MailletSplitN907.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN907.split24 c h6 hr hb⟩

end SplitOneN907

#print axioms SplitOneN907.split907
