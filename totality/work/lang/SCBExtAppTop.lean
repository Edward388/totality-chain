/-
  lang/SCBExtAppTop — SC_MAP steps S4c/S4e on the exterior model (the fundamental class of a product). With the
  Künneth basis s ++ t of lang/SCBExtApp, the top class (lang/SCBExtPD, lang/SCBExtTop) and the unit class
  (lang/SCBExtBot) of A × B are the products of those of A and B:
      top g ++ top h = top (h + g)                                                                 (top_app)
      bot g ++ bot h = bot (h + g)                                                                 (bot_app)
  the analogue of [A × B] = [A] × [B] and 1_(A × B) = 1_A × 1_B.
    top_app, bot_app
  Lean 4 core plus lang/SCBExtBot; proofs by structural recursion, no axioms.
-/
import lang.SCBExtBot

namespace SCBExtAppTop

open SCBExtMul SCBExtEnc SCBExtStar SCBExtPD SCBExtBot

/-- **[A × B] = [A] × [B].** -/
theorem top_app (h : Nat) : ∀ g, top g ++ top h = top (h + g)
  | 0 => rfl
  | g + 1 => by
    show 3 :: (top g ++ top h) = 3 :: top (h + g)
    rw [top_app h g]

/-- **1_(A × B) = 1_A × 1_B.** -/
theorem bot_app (h : Nat) : ∀ g, bot g ++ bot h = bot (h + g)
  | 0 => rfl
  | g + 1 => by
    show 0 :: (bot g ++ bot h) = 0 :: bot (h + g)
    rw [bot_app h g]

end SCBExtAppTop

#print axioms SCBExtAppTop.top_app
#print axioms SCBExtAppTop.bot_app
