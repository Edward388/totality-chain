import hodge.SplitUpTo227
import hodge.MailletSplitN821

/-
  hodge/SplitOneN821.lean — T41 (goals G529b, G526b at p = 821): the statement of hodge/SplitUpTo227 at p = 821,
  from the negacyclic Maillet certificate hodge/MailletSplitN821.
  Lean 4 core.
-/

namespace SplitOneN821
open SplitUpTo227

theorem split821 : Pairs 821 ∧ Split6 821 :=
  ⟨fun c hr hb => MailletSplitN821.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN821.split24 c h6 hr hb⟩

end SplitOneN821

#print axioms SplitOneN821.split821
