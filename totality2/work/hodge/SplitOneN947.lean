import hodge.SplitUpTo227
import hodge.MailletSplitN947

/-
  hodge/SplitOneN947.lean — T41 (goals G529b, G526b at p = 947): the statement of hodge/SplitUpTo227 at p = 947,
  from the negacyclic Maillet certificate hodge/MailletSplitN947.
  Lean 4 core.
-/

namespace SplitOneN947
open SplitUpTo227

theorem split947 : Pairs 947 ∧ Split6 947 :=
  ⟨fun c hr hb => MailletSplitN947.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN947.split24 c h6 hr hb⟩

end SplitOneN947

#print axioms SplitOneN947.split947
