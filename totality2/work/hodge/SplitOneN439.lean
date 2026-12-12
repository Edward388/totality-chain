import hodge.SplitUpTo227
import hodge.MailletSplitN439

/-
  hodge/SplitOneN439.lean — T41 (goals G529b, G526b at p = 439): the statement of hodge/SplitUpTo227 at p = 439,
  from the negacyclic Maillet certificate hodge/MailletSplitN439.
  Lean 4 core.
-/

namespace SplitOneN439
open SplitUpTo227

theorem split439 : Pairs 439 ∧ Split6 439 :=
  ⟨fun c hr hb => MailletSplitN439.all_pairs c hr hb, fun c h6 hr hb => MailletSplitN439.split24 c h6 hr hb⟩

end SplitOneN439

#print axioms SplitOneN439.split439
