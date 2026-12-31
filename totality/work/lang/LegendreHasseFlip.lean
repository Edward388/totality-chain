/-
  lang/LegendreHasseFlip — LGL Shimura step E10 (the Deuring polynomials under λ ↦ 1 − λ, modulo p). For
  H_2 = 1 + 4λ + λ^2 (p = 5), H_3 = 1 + 9λ + 9λ^2 + λ^3 (p = 7), H_5 = 1 + 25λ + 100λ^2 + 100λ^3 + 25λ^4 + λ^5 (p = 11):
      H_2(1 − λ) − H_2(λ) = 5 (1 − 2λ)                                                             (flip2)
      H_3(1 − λ) + H_3(λ) = 7 · 3 (1 − λ + λ^2)                                                    (flip3)
      H_5(1 − λ) + H_5(λ) = 11 (23 − 55λ + 60λ^2 − 10λ^3 + 5λ^4)                                   (flip5)
  exact identities over any commutative ring: so H_m(1 − λ) ≡ (−1)^m H_m(λ) mod p, and the supersingular parameters
  are stable under λ ↦ 1 − λ (the twist E_λ ↔ E_(1−λ) of lang/LegendreSym), as under λ ↦ 1/λ (lang/LegendreHassePal).
    flip2, flip3, flip5
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace LegendreHasseFlip

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **H_2(1 − λ) − H_2(λ) = 5 (1 − 2λ).** -/
theorem flip2 (l : R) : K.add (K.add (K.add K.one (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.add K.one (K.neg l)))) (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l)))) (K.neg (K.add (K.add K.one (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) l)) (K.mul l l)))
    = K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add K.one (K.neg (K.add l l))) := by
  lib_ring

/-- **H_3(1 − λ) + H_3(λ) = 7 · 3 (1 − λ + λ^2).** -/
theorem flip3 (l : R) : K.add (K.add (K.add (K.add K.one (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.add K.one (K.neg l)))) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l))))) (K.mul (K.add K.one (K.neg l)) (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l))))) (K.add (K.add (K.add K.one (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) l)) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul l l))) (K.mul l (K.mul l l)))
    = K.mul (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one (K.neg l)) (K.mul l l))) := by
  lib_ring

set_option maxHeartbeats 0 in
/-- **H_5(1 − λ) + H_5(λ) = 11 (23 − 55λ + 60λ^2 − 10λ^3 + 5λ^4).** -/
theorem flip5 (l : R) : K.add (K.add (K.add (K.add (K.add (K.add K.one (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add K.one (K.neg l)))) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l))))) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul (K.add K.one (K.neg l)) (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l)))))) (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.mul (K.add K.one (K.neg l)) (K.mul (K.add K.one (K.neg l)) (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l))))))) (K.mul (K.add K.one (K.neg l)) (K.mul (K.add K.one (K.neg l)) (K.mul (K.add K.one (K.neg l)) (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l))))))) (K.add (K.add (K.add (K.add (K.add K.one (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) l)) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul l l))) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul l (K.mul l l)))) (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.mul l (K.mul l (K.mul l l))))) (K.mul l (K.mul l (K.mul l (K.mul l l)))))
    = K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add (K.add (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add K.one K.one) K.one) K.one)) (K.add (K.add K.one K.one) K.one)) (K.neg (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one)) l))) (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one)) (K.mul l l)))
        (K.neg (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add K.one K.one)) (K.mul l (K.mul l l))))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul l (K.mul l (K.mul l l))))) := by
  lib_ring

end

end LegendreHasseFlip

#print axioms LegendreHasseFlip.flip2
#print axioms LegendreHasseFlip.flip3
#print axioms LegendreHasseFlip.flip5
