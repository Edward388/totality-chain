import hodge.SplitUpTo227
import hodge.MailletSplitP383

/-
  hodge/SplitOne383.lean — T41 (goals G529b, G526b at p = 383): the statement of hodge/SplitUpTo227 at p = 383, from the
  block Maillet certificate hodge/MailletSplitP383.
  Lean 4 core.
-/

namespace SplitOne383
open SplitUpTo227

theorem split383 : Pairs 383 ∧ Split6 383 :=
  ⟨fun c hr hb => MailletSplitP383.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP383.split24 c h6 hr hb⟩

end SplitOne383

#print axioms SplitOne383.split383
