import hodge.SplitUpTo227
import hodge.MailletSplitP349

/-
  hodge/SplitOne349.lean — T41 (goals G529b, G526b at p = 349): the statement of hodge/SplitUpTo227 at p = 349, from the
  block Maillet certificate hodge/MailletSplitP349.
  Lean 4 core.
-/

namespace SplitOne349
open SplitUpTo227

theorem split349 : Pairs 349 ∧ Split6 349 :=
  ⟨fun c hr hb => MailletSplitP349.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP349.split24 c h6 hr hb⟩

end SplitOne349

#print axioms SplitOne349.split349
