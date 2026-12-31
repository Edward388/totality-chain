/-
  lang/SCBExtBot — SC_MAP step S4c on the exterior model (the bottom degree is one-dimensional). In the basis e_s of
  Λ^*(R^(2g)) (digit lists s of length g, digits 0–3 of degrees 0, 1, 1, 2; lang/SCBExtEnc), a basis vector of degree
  0 has all digits 0:
      Valid g s,  deg e_s = 0  ⇒  s = bot g                                                         (bot_unique)
      bot g is valid of degree 0, and σ(bot g) = top g                                            (bot_valid, deg_bot, sig_bot)
  so H^0 is spanned by the unit 1 = e_bot (the analogue of connectedness), and Poincaré duality σ (lang/SCBExtPD)
  exchanges it with the top class of lang/SCBExtTop.
    bot, dgd_zero, bot_unique, bot_valid, deg_bot, sig_bot
  Lean 4 core plus lang/SCBExtTop; proofs by structural recursion, no axioms.
-/
import lang.SCBExtTop

namespace SCBExtBot

open SCBExtMul SCBExtEnc SCBExtStar SCBExtPD SCBExtDeg SCBExtTop

/-- the bottom digit list 0 0 … 0 (the unit class). -/
def bot : Nat → List Nat
  | 0 => []
  | g + 1 => 0 :: bot g

theorem dgd_zero : ∀ d : Nat, d < 4 → dgd d = 0 → d = 0
  | 0, _, _ => rfl
  | 1, _, h => Nat.noConfusion h
  | 2, _, h => Nat.noConfusion h
  | 3, _, h => Nat.noConfusion h
  | d + 4, h, _ => (lt4_absurd d h).elim

/-- **a basis vector of degree 0 is the unit class.** -/
theorem bot_unique : ∀ g s, Valid g s → D s = 0 → s = bot g
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => False.elim h
  | _ + 1, [], h, _ => False.elim h
  | g + 1, d :: s, h, h0 => by
    have h' : d < 4 ∧ Valid g s := h
    have k := add_eq_zero_l (dgd d) (D s) h0
    show d :: s = 0 :: bot g
    rw [dgd_zero d h'.1 k.1, bot_unique g s h'.2 k.2]

theorem bot_valid : ∀ g, Valid g (bot g)
  | 0 => trivial
  | g + 1 => ⟨Nat.succ_le_succ (Nat.zero_le 3), bot_valid g⟩

theorem deg_bot : ∀ g, D (bot g) = 0
  | 0 => rfl
  | g + 1 => by
    show 0 + D (bot g) = 0
    rw [deg_bot g]

/-- **Poincaré duality exchanges the unit class and the top class.** -/
theorem sig_bot : ∀ g, sig (bot g) = top g
  | 0 => rfl
  | g + 1 => by
    show sd 0 :: sig (bot g) = 3 :: top g
    rw [sig_bot g]
    rfl

end SCBExtBot

#print axioms SCBExtBot.bot
#print axioms SCBExtBot.dgd_zero
#print axioms SCBExtBot.bot_unique
#print axioms SCBExtBot.bot_valid
#print axioms SCBExtBot.deg_bot
#print axioms SCBExtBot.sig_bot
