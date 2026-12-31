/-
  lang/LegendreC6 — LGL Shimura step E10 (c_6 of the Legendre family). For y^2 = x (x − 1)(x − λ)
  (a_2 = −(1 + λ), a_4 = λ, a_6 = 0) the core p_6 of c_6 = 32 p_6 (lang/WeierC6) factors as
      p_6 = (λ + 1)(λ − 2)(2 λ − 1)                                                              (leg_p6)
  so c_6 vanishes exactly at the orbit λ ∈ {−1, 2, 1/2} of j = 1728 (the harmonic points, lang/LegendreJ1728), and by
  lang/WeierC4C6 j − 1728 = c_6^2/Δ on the Legendre family.
    leg_p6
  Lean 4 core plus lang/WeierC6; proofs by hand (lib_ring), no axioms.
-/
import lang.WeierC6

namespace LegendreC6

open DetChain LibRing WeierC4 WeierC6

section
variable {R : Type} (K : CRing R)

/-- **p_6 = (λ + 1)(λ − 2)(2λ − 1) on the Legendre family.** -/
theorem leg_p6 (l : R) : p6 K (K.neg (K.add K.one l)) l K.zero
    = K.mul (K.mul (K.add l K.one) (K.add l (K.neg (two K)))) (K.add (K.mul (two K) l) (K.neg K.one)) := by
  unfold p6 two
  lib_ring

end

end LegendreC6

#print axioms LegendreC6.leg_p6
