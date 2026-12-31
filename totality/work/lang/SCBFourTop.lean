/-
  lang/SCBFourTop — SC_MAP step S11-B6 (Fourier route): the Fourier map exchanges the unit class and the top class.
  With F of lang/SCBFourSg (digit map σ, lang/SCBFourPD) and bot, top of lang/SCBExtBot, lang/SCBExtPD:
      σ(top g) = bot g                                                                             (sig_top)
      (F f)(bot g) = ± f(top g),   (F f)(top g) = ± f(bot g)                                      (four_bot, four_top)
  with the signs ε(top g), ε(bot g) of lang/SCBFourSg: F sends the class of a point (top degree) to a multiple of the
  fundamental class 1 and conversely, as the Fourier–Mukai transform does on an abelian variety. B6 (algebraicity of
  F) stays open.
    sig_top, four_bot, four_top
  Lean 4 core plus lang/SCBFourPD and lang/SCBExtBot; proofs by rewriting, no axioms.
-/
import lang.SCBFourPD
import lang.SCBExtBot

namespace SCBFourTop

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBExtPD SCBFourSg SCBFourPD SCBExtBot

section
variable {R : Type} (K : CRing R)

/-- σ(top g) = bot g. -/
theorem sig_top (g : Nat) : sig (top g) = bot g := by
  rw [← sig_bot g, sig_sig]

/-- **(F f)(bot) = ± f(top).** -/
theorem four_bot (g : Nat) (f : List Nat → R) : Fs K f (bot g) = cn K (par (top g)) (f (top g)) := by
  show cn K (par (phs (bot g))) (f (phs (bot g))) = cn K (par (top g)) (f (top g))
  rw [phs_sig (bot g), sig_bot g]

/-- **(F f)(top) = ± f(bot).** -/
theorem four_top (g : Nat) (f : List Nat → R) : Fs K f (top g) = cn K (par (bot g)) (f (bot g)) := by
  show cn K (par (phs (top g))) (f (phs (top g))) = cn K (par (bot g)) (f (bot g))
  rw [phs_sig (top g), sig_top g]

end

end SCBFourTop

#print axioms SCBFourTop.sig_top
#print axioms SCBFourTop.four_bot
#print axioms SCBFourTop.four_top
