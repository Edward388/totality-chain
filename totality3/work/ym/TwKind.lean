/-
  ym/TwKind — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 62): the size of the powers which occur in the
  errors of one mode, for a slowly moving background.
  Λ ε = 1, ε one over the side up to a factor; U ≤ Λ A, A the inverse of the mode number up to a factor; E = |e|² ≤ ε⁴ D: the background moves by ε² per
  step, as it does when it is the straight interpolation between two times at a distance of the size of the side.
    Slow     the hypothesis: E ≤ ε⁴ D
    e2       U² E ≤ ε² A² D
    e3       **U³ E ≤ ε A³ D**
    e4       **U⁴ E ≤ A⁴ D**, the quantity which has to be small for the barrier of ym/TwMode2
    lu       L U U' ≤ l A² for L ≤ ε² l
    qd       the terms of second order: (9 u² + 3 g u⁴) (2 U² E)² ≤ ε (36 ε A⁶ D² + 12 c A⁷ D²) when g u ≤ c, u ≤ U
  LIMIT OF THE METHOD (by hand): the constant mode itself moves by |e|² of the size 1/(β side³) per step, so U⁴ E is of the size side/β, which is not
  small for sides much larger than β.  So the background of the determinant must be the interpolation and not the path of the constant mode itself; the
  difference of the two is then one more fluctuating mode.  That split of the kernel is not made here.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwDuo

namespace TwKind

open YMChain QBinom UVRec GaussLoss
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **the background moves slowly** -/
def Slow (ε D E : R) : Prop := O.le E (K.mul (K.mul (K.mul ε ε) (K.mul ε ε)) D)

variable (Λ ε A D E U U' : R) (hl : K.mul Λ ε = K.one) (U0 : O.le K.zero U) (U0' : O.le K.zero U') (hU : O.le U (K.mul Λ A)) (hU' : O.le U' (K.mul Λ A))
  (E0 : O.le K.zero E) (hE : Slow K O ε D E)

include hl U0 U0' hU hU' E0 hE in
theorem e2 : O.le (K.mul (K.mul U U') E) (K.mul (K.mul ε ε) (K.mul (K.mul A A) D)) := by
  refine O.le_trans _ _ _ (mul2 K O _ _ _ _ (O.mul_nonneg _ _ U0 U0') E0 (mul2 K O _ _ _ _ U0 U0' hU hU') hE) (R2aAbs.leq K O _ _ ?_)
  have f : K.mul (K.mul (K.mul Λ A) (K.mul Λ A)) (K.mul (K.mul (K.mul ε ε) (K.mul ε ε)) D) = K.mul (K.mul (K.mul Λ ε) (K.mul Λ ε)) (K.mul (K.mul ε ε) (K.mul (K.mul A A) D)) := by lib_ring
  rw [f, hl]
  lib_ring

include hl U0 hU E0 hE in
/-- **the third power** -/
theorem e3 : O.le (K.mul U (K.mul (K.mul U U) E)) (K.mul ε (K.mul (K.mul A (K.mul A A)) D)) := by
  refine O.le_trans _ _ _ (mul2 K O _ _ _ _ U0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0) E0) hU (e2 K O Λ ε A D E U U hl U0 U0 hU hU E0 hE)) (R2aAbs.leq K O _ _ ?_)
  have f : K.mul (K.mul Λ A) (K.mul (K.mul ε ε) (K.mul (K.mul A A) D)) = K.mul (K.mul Λ ε) (K.mul ε (K.mul (K.mul A (K.mul A A)) D)) := by lib_ring
  rw [f, hl]
  lib_ring

include hl U0 hU E0 hE in
/-- **the fourth power** -/
theorem e4 : O.le (K.mul U (K.mul U (K.mul (K.mul U U) E))) (K.mul (K.mul (K.mul A A) (K.mul A A)) D) := by
  refine O.le_trans _ _ _ (mul2 K O _ _ _ _ U0 (O.mul_nonneg _ _ U0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0) E0)) hU (e3 K O Λ ε A D E U hl U0 hU E0 hE)) (R2aAbs.leq K O _ _ ?_)
  have f : K.mul (K.mul Λ A) (K.mul ε (K.mul (K.mul A (K.mul A A)) D)) = K.mul (K.mul Λ ε) (K.mul (K.mul (K.mul A A) (K.mul A A)) D) := by lib_ring
  rw [f, hl]
  lib_ring

include hl U0 U0' hU hU' in
theorem lu (L l : R) (L0 : O.le K.zero L) (hL : O.le L (K.mul (K.mul ε ε) l)) : O.le (K.mul L (K.mul U U')) (K.mul l (K.mul A A)) := by
  refine O.le_trans _ _ _ (mul2 K O _ _ _ _ L0 (O.mul_nonneg _ _ U0 U0') hL (mul2 K O _ _ _ _ U0 U0' hU hU')) (R2aAbs.leq K O _ _ ?_)
  have f : K.mul (K.mul (K.mul ε ε) l) (K.mul (K.mul Λ A) (K.mul Λ A)) = K.mul (K.mul (K.mul Λ ε) (K.mul Λ ε)) (K.mul l (K.mul A A)) := by lib_ring
  rw [f, hl]
  lib_ring

include hl U0 hU E0 hE in
/-- **the terms of second order** -/
theorem qd (h1 : O.le K.zero K.one) (g u c : R) (u0 : O.le K.zero u) (hu : O.le u U) (c0 : O.le K.zero c) (hg : O.le (K.mul g u) c) :
    O.le (K.mul (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul u u)) (K.mul (K.add K.one (tw K)) (K.mul g (K.mul (K.mul u u) (K.mul u u)))))
        (K.mul (K.mul (tw K) (K.mul (K.mul U U) E)) (K.mul (tw K) (K.mul (K.mul U U) E))))
      (K.mul ε (K.add (K.mul (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul (tw K) (tw K))) (K.mul ε (K.mul (K.mul (K.mul A (K.mul A A)) D) (K.mul (K.mul A (K.mul A A)) D))))
        (K.mul (K.mul (K.mul (K.add K.one (tw K)) (K.mul (tw K) (tw K))) c) (K.mul (K.mul (K.mul A (K.mul A A)) D) (K.mul (K.mul (K.mul A A) (K.mul A A)) D))))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have s0 := nn_add K O _ _ h1 t0
  have m0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0) E0
  have m3 := O.mul_nonneg _ _ U0 m0
  have a3 := e3 K O Λ ε A D E U hl U0 hU E0 hE
  have a4 := e4 K O Λ ε A D E U hl U0 hU E0 hE
  have b1 := mul2 K O _ _ _ _ m3 m3 a3 a3
  have b2 := mul2 K O _ _ _ _ m3 (O.mul_nonneg _ _ U0 m3) a3 a4
  have uu := mul2 K O _ _ _ _ u0 u0 hu hu
  have u3 := mul2 K O _ _ _ _ u0 (O.mul_nonneg _ _ u0 u0) hu uu
  have v3 := O.mul_nonneg _ _ u0 (O.mul_nonneg _ _ u0 u0)
  have g3 := O.mul_nonneg _ _ v3 (to_sub K O _ _ hg)
  have g4 := O.mul_nonneg _ _ c0 (to_sub K O _ _ u3)
  have k2 := O.mul_nonneg _ _ t0 t0
  have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ s0 s0) k2) (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ m0 m0) (to_sub K O _ _ uu)) (to_sub K O _ _ b1))
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ s0 k2) (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ m0 m0) (nn_add K O _ _ g3 g4)) (O.mul_nonneg _ _ c0 (to_sub K O _ _ b2)))
  refine of_cert K O _ _ _ (nn_add K O _ _ p1 p2) ?_
  generalize tw K = t
  lib_ring

end TwKind
#print axioms TwKind.e2
#print axioms TwKind.e3
#print axioms TwKind.e4
#print axioms TwKind.lu
#print axioms TwKind.qd
