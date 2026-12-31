/-
  lang/LegendreHassePal — LGL Shimura step E10 (the Deuring polynomials are palindromic). For
  H_3(λ) = 1 + 9λ + 9λ^2 + λ^3 (p = 7, lang/LegendreHasse7) and H_5(λ) = 1 + 25λ + 100λ^2 + 100λ^3 + 25λ^4 + λ^5
  (p = 11, lang/LegendreHasse11):
      λ μ = 1   ⇒   λ^3 H_3(μ) = H_3(λ),   λ^5 H_5(μ) = H_5(λ)                                    (pal3, pal5)
  so λ is a root of H_m exactly when 1/λ is: the supersingular parameters are stable under λ ↦ 1/λ, matching the curve
  isomorphism E_λ ≅ E_(1/λ) of lang/LegendreSym.
    pal3, pal5
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace LegendreHassePal

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **λ μ = 1 ⇒ λ^3 H_3(μ) = H_3(λ).** -/
theorem pal3 (l m : R) (h : K.mul l m = K.one) : K.mul (K.mul l (K.mul l l)) (K.add (K.add (K.add K.one (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) m)) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul m m))) (K.mul m (K.mul m m))) = (K.add (K.add (K.add K.one (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) l)) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul l l))) (K.mul l (K.mul l l))) := by
  have e : K.mul (K.mul l (K.mul l l)) (K.add (K.add (K.add K.one (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) m)) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul m m))) (K.mul m (K.mul m m))) = (K.add (K.add (K.add (K.mul l (K.mul l l)) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul l l) (K.mul l m)))) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul l (K.mul (K.mul l m) (K.mul l m))))) (K.mul (K.mul l m) (K.mul (K.mul l m) (K.mul l m)))) := by lib_ring
  rw [e, h]
  lib_ring

/-- **λ μ = 1 ⇒ λ^5 H_5(μ) = H_5(λ).** -/
theorem pal5 (l m : R) (h : K.mul l m = K.one) : K.mul (K.mul l (K.mul l (K.mul l (K.mul l l)))) (K.add (K.add (K.add (K.add (K.add K.one (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) m)) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul m m))) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul m (K.mul m m)))) (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.mul m (K.mul m (K.mul m m))))) (K.mul m (K.mul m (K.mul m (K.mul m m))))) = (K.add (K.add (K.add (K.add (K.add K.one (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) l)) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul l l))) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul l (K.mul l l)))) (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.mul l (K.mul l (K.mul l l))))) (K.mul l (K.mul l (K.mul l (K.mul l l))))) := by
  have e : K.mul (K.mul l (K.mul l (K.mul l (K.mul l l)))) (K.add (K.add (K.add (K.add (K.add K.one (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) m)) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul m m))) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul m (K.mul m m)))) (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.mul m (K.mul m (K.mul m m))))) (K.mul m (K.mul m (K.mul m (K.mul m m))))) = (K.add (K.add (K.add (K.add (K.add (K.mul l (K.mul l (K.mul l (K.mul l l)))) (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.mul (K.mul l (K.mul l (K.mul l l))) (K.mul l m)))) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul (K.mul l (K.mul l l)) (K.mul (K.mul l m) (K.mul l m))))) (K.mul (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.mul (K.mul l l) (K.mul (K.mul l m) (K.mul (K.mul l m) (K.mul l m)))))) (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)) (K.mul l (K.mul (K.mul l m) (K.mul (K.mul l m) (K.mul (K.mul l m) (K.mul l m))))))) (K.mul (K.mul l m) (K.mul (K.mul l m) (K.mul (K.mul l m) (K.mul (K.mul l m) (K.mul l m)))))) := by lib_ring
  rw [e, h]
  lib_ring

end

end LegendreHassePal

#print axioms LegendreHassePal.pal3
#print axioms LegendreHassePal.pal5
