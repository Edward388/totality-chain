import hodge.SplitUpTo227
import hodge.MailletSplitN541

/-
  hodge/SplitOneN541.lean — T41 (goals G529b, G526b at p = 541): the statement of hodge/SplitUpTo227 at p = 541,
  from the negacyclic Maillet certificate hodge/MailletSplitN541.
  Lean 4 core.
-/

namespace SplitOneN541
open SplitUpTo227

theorem split541 : Pairs 541 ∧ Split6 541 :=
  ⟨fun c hr hb => MailletSplitN541.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN541.split24 c h6 hr hb⟩

end SplitOneN541

#print axioms SplitOneN541.split541
