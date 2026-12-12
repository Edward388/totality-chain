import hodge.SplitUpTo227
import hodge.MailletSplitN709

/-
  hodge/SplitOneN709.lean — T41 (goals G529b, G526b at p = 709): the statement of hodge/SplitUpTo227 at p = 709,
  from the negacyclic Maillet certificate hodge/MailletSplitN709.
  Lean 4 core.
-/

namespace SplitOneN709
open SplitUpTo227

theorem split709 : Pairs 709 ∧ Split6 709 :=
  ⟨fun c hr hb => MailletSplitN709.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN709.split24 c h6 hr hb⟩

end SplitOneN709

#print axioms SplitOneN709.split709
