/-
  lang/WeierC4C6 — LGL Shimura step, piece E10 (the relation between the invariants). For
  y^2 = x^3 + a_2 x^2 + a_4 x + a_6 with q_4 = a_2^2 − 3 a_4 (c_4 = 16 q_4, lang/WeierC4), p_6 = −2 a_2^3 + 9 a_2 a_4 − 27 a_6
  (c_6 = 32 p_6, lang/WeierC6) and the cubic discriminant dcub (Δ = 16 dcub, lang/WeierTrans):
      4 q_4^3 − p_6^2 = 27 dcub                                                                  (q4p6_disc)
  i.e. c_4^3 − c_6^2 = 4096 q_4^3 − 1024 p_6^2 = 1024 · 27 dcub = 1728 Δ, the classical relation; so j = c_4^3/Δ and
  j − 1728 = c_6^2/Δ (compare lang/LegendreJ1728 on the Legendre family).
    q4, q4p6_disc
  Lean 4 core plus lang/WeierC6 and lang/WeierTrans; proofs by hand (lib_ring), no axioms.
-/
import lang.WeierC6
import lang.WeierTrans

namespace WeierC4C6

open DetChain LibRing WeierC4 WeierC6 WeierTrans

section
variable {R : Type} (K : CRing R)

/-- q_4 = a_2^2 − 3 a_4 (c_4 = 16 q_4). -/
def q4 (a2 a4 : R) : R := K.add (K.mul a2 a2) (K.neg (K.mul (three K) a4))

set_option maxHeartbeats 0 in
/-- **4 q_4^3 − p_6^2 = 27 dcub, i.e. c_4^3 − c_6^2 = 1728 Δ.** -/
theorem q4p6_disc (a2 a4 a6 : R) :
    K.add (K.mul (K.mul (two K) (two K)) (K.mul (q4 K a2 a4) (K.mul (q4 K a2 a4) (q4 K a2 a4))))
      (K.neg (K.mul (p6 K a2 a4 a6) (p6 K a2 a4 a6)))
    = K.mul (K.mul (three K) (K.mul (three K) (three K))) (dcub K a2 a4 a6) := by
  unfold q4 p6 dcub dcubH three two
  lib_ring

end

end WeierC4C6

#print axioms WeierC4C6.q4
#print axioms WeierC4C6.q4p6_disc
