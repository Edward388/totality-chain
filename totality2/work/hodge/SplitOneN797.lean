import hodge.SplitUpTo227
import hodge.MailletSplitN797

/-
  hodge/SplitOneN797.lean — T41 (goals G529b, G526b at p = 797): the statement of hodge/SplitUpTo227 at p = 797,
  from the negacyclic Maillet certificate hodge/MailletSplitN797.
  Lean 4 core.
-/

namespace SplitOneN797
open SplitUpTo227

theorem split797 : Pairs 797 ∧ Split6 797 :=
  ⟨fun c hr hb => MailletSplitN797.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN797.split24 c h6 hr hb⟩

end SplitOneN797

#print axioms SplitOneN797.split797
