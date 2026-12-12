import hodge.SplitUpTo227
import hodge.MailletSplitN641

/-
  hodge/SplitOneN641.lean — T41 (goals G529b, G526b at p = 641): the statement of hodge/SplitUpTo227 at p = 641,
  from the negacyclic Maillet certificate hodge/MailletSplitN641.
  Lean 4 core.
-/

namespace SplitOneN641
open SplitUpTo227

theorem split641 : Pairs 641 ∧ Split6 641 :=
  ⟨fun c hr hb => MailletSplitN641.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN641.split24 c h6 hr hb⟩

end SplitOneN641

#print axioms SplitOneN641.split641
