import hodge.SplitUpTo227
import hodge.MailletSplitP251

/-
  hodge/SplitOne251.lean — T41 (goals G529b, G526b at p = 251): the statement of hodge/SplitUpTo227 at p = 251, from the
  block Maillet certificate hodge/MailletSplitP251.
  Lean 4 core.
-/

namespace SplitOne251
open SplitUpTo227

theorem split251 : Pairs 251 ∧ Split6 251 :=
  ⟨fun c hr hb => MailletSplitP251.all_pairs c hr hb, fun c h6 hr hb => MailletSplitP251.split24 c h6 hr hb⟩

end SplitOne251

#print axioms SplitOne251.split251
