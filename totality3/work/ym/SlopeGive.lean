/-
  ym/SlopeGive — T45, MK-start: an explicit row gain from giving up a little of the slope of the reference.
  The fixed gain of ym/TwoSlopeSmall.all_ex is only known to exist and depends on the reference, and the reference has to be chosen
  after the level S of the Wilson list; so it cannot be used for the first steps.  Comparing with a slightly larger base Q > P gives
  a gain with an explicit size instead, and the loss is a change of the coupling that can be summed over the steps:
    pow_gain    (1 + μ) P ≤ Q gives (1 + μ) P^(m+1) ≤ Q^(m+1)
    row_give    **a row bound α A' ≤ c P^(m+1) A gives (1 + μ) α A' ≤ c Q^(m+1) A**, the hypothesis gain of ym/RowLow.row_half
  Lean 4 core only, no axioms.
-/
import ym.UVRec
import ym.AreaLower

namespace SlopeGive

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pow_gain (h1 : O.le K.zero K.one) (P Q μ : R) (hP : O.le K.zero P) (hμ : O.le K.zero μ)
    (h : O.le (K.mul (K.add K.one μ) P) Q) : ∀ m,
    O.le (K.mul (K.add K.one μ) (pwR K P (m + 1))) (pwR K Q (m + 1))
  | 0 => by
    show O.le (K.mul (K.add K.one μ) (K.mul K.one P)) (K.mul K.one Q)
    rw [K.one_mul, K.one_mul]
    exact h
  | m + 1 => by
    have ih := pow_gain h1 P Q μ hP hμ h m
    have p := AreaLower.pw_nn K O P hP h1 (m + 1)
    have mp := O.mul_nonneg _ _ hμ hP
    have hQ : O.le K.zero Q := O.le_trans _ _ _ (O.mul_nonneg _ _ (UVRec.nn_add K O _ _ h1 hμ) hP) h
    have a := O.mul_nonneg _ _ hQ (UVRec.to_sub K O _ _ ih)
    have b := O.mul_nonneg _ _ p (UVRec.to_sub K O _ _ h)
    have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ hμ p) hQ
    show O.le (K.mul (K.add K.one μ) (K.mul (pwR K P (m + 1)) P)) (K.mul (pwR K Q (m + 1)) Q)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a b) c) ?_
    generalize pwR K P (m + 1) = x
    generalize pwR K Q (m + 1) = y
    lib_ring

/-- **an explicit gain for one row** -/
theorem row_give (h1 : O.le K.zero K.one) (P Q μ : R) (hP : O.le K.zero P) (hμ : O.le K.zero μ)
    (h : O.le (K.mul (K.add K.one μ) P) Q) (m : Nat) (α c A A' : R) (hc : O.le K.zero c) (hA : O.le K.zero A)
    (row : O.le (K.mul α A') (K.mul (K.mul c (pwR K P (m + 1))) A)) :
    O.le (K.mul (K.mul (K.add K.one μ) α) A') (K.mul (K.mul c (pwR K Q (m + 1))) A) := by
  have g := pow_gain K O h1 P Q μ hP hμ h m
  have a := O.mul_nonneg _ _ (UVRec.nn_add K O _ _ h1 hμ) (UVRec.to_sub K O _ _ row)
  have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ hc hA) (UVRec.to_sub K O _ _ g)
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a b) ?_
  generalize pwR K P (m + 1) = x
  generalize pwR K Q (m + 1) = y
  lib_ring

end SlopeGive

#print axioms SlopeGive.pow_gain
#print axioms SlopeGive.row_give
