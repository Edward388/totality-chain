import hodge.SplitUpTo227
import hodge.MailletSplitP311

/-
  hodge/SplitOne311.lean — T41 (goals G529b, G526b at p = 311): the statement of hodge/SplitUpTo227 at p = 311, from the
  block Maillet certificate hodge/MailletSplitP311.
  Lean 4 core.
-/

namespace SplitOne311
open SplitUpTo227

theorem split311 : Pairs 311 ∧ Split6 311 :=
  ⟨fun c hr hb => MailletSplitP311.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP311.split24 c h6 hr hb⟩

end SplitOne311

#print axioms SplitOne311.split311
