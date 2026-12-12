import hodge.SplitUpTo227
import hodge.MailletSplitN401

/-
  hodge/SplitOneN401.lean — T41 (goals G529b, G526b at p = 401): the statement of hodge/SplitUpTo227 at p = 401,
  from the negacyclic Maillet certificate hodge/MailletSplitN401.
  Lean 4 core.
-/

namespace SplitOneN401
open SplitUpTo227

theorem split401 : Pairs 401 ∧ Split6 401 :=
  ⟨fun c hr hb => MailletSplitN401.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN401.split24 c h6 hr hb⟩

end SplitOneN401

#print axioms SplitOneN401.split401
