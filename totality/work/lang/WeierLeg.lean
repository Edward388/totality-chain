/-
  lang/WeierLeg — LGL Shimura step, piece E10 (the Legendre curve in Weierstrass form). For y^2 = x(x − 1)(x − λ),
  i.e. a_2 = −(1 + λ), a_4 = λ, a_6 = 0 (legA2), the invariants of lang/WeierC4 and lang/WeierTrans are
      c_4 = 16 (λ^2 − λ + 1),   Δ = 16 λ^2 (λ − 1)^2                                       (leg_c4, leg_disc)
  so j = c_4^3 / Δ = 256 (λ^2 − λ + 1)^3 / (λ^2 (λ − 1)^2), the Legendre j-invariant of lang/LegendreJ, and the curve is
  smooth exactly when λ and λ − 1 are units (lang/LegendreSmooth).
    legA2, leg_c4, leg_disc
  Lean 4 core plus lang/WeierTrans; proofs by hand (lib_ring), no axioms.
-/
import lang.WeierTrans

namespace WeierLeg

open DetChain LibRing WeierC4 WeierTrans

section
variable {R : Type} (K : CRing R)

def legA2 (l : R) : R := K.neg (K.add K.one l)

theorem leg_c4 (l : R) :
    c4G K (legA2 K l) l = K.mul (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))) (K.add (K.add (K.mul l l) (K.neg l)) K.one) := by
  unfold c4G legA2 three two
  lib_ring

theorem leg_disc (l : R) :
    discG K (legA2 K l) l K.zero
      = K.mul (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))) (K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) := by
  unfold discG dcub dcubH legA2 three two
  lib_ring

end

end WeierLeg

#print axioms WeierLeg.legA2
#print axioms WeierLeg.leg_c4
#print axioms WeierLeg.leg_disc
