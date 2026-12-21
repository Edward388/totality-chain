/-
  lib/acc/AccAmpParam.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: parameters. With
  h = (K+1)·2^t = c·d (agreement threshold h + d, i.e. a 1/2 + 1/(2c) fraction of the code length 2h) and
  2·n·c² ≤ K + 1, the advice positions satisfy (|A| + 1)·n ≤ K + 1 (amp_param): the advice length is at most
  (K+1)/n, independent of the table length once K+1 is a fixed multiple of n·c².
    amp_param
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpBound

namespace LibAccAmpParam
open LibAccNWGen LibAccConcatPos LibAccJohnson1 LibAccJohnson2 LibAccAdvice LibAccEncW LibAccAmpNP LibAccAmpBound LibZp

/-- **AmpNP with concrete parameters.** -/
theorem amp_param (m : Nat) (hp : Prime1 (LibEulerCrit.k m)) (hK : 2 ≤ LibEulerCrit.k m + 1) (n t c d : Nat)
    (hT : LibEulerCrit.k m + 1 ≤ 2 ^ (t + 1)) (hcd : (LibEulerCrit.k m + 1) * 2 ^ t = c * d) (hc : 1 ≤ c)
    (hKn : 2 * n * (c * c) ≤ LibEulerCrit.k m + 1) (fw y : List Bool)
    (hfw : fw.length = 2 * ((LibEulerCrit.k m + 1) * 2 ^ t)) (hy : y.length = n)
    (hya : (LibEulerCrit.k m + 1) * 2 ^ t + d ≤ agr (encA (LibEulerCrit.k m) t y) fw) :
    ∃ A : List Nat, (A.length + 1) * n ≤ LibEulerCrit.k m + 1 ∧
      ∀ z, z.length = n → (LibEulerCrit.k m + 1) * 2 ^ t + d ≤ agr (encA (LibEulerCrit.k m) t z) fw →
        agreeOn A y z = true → z = y := by
  have hT1 : 1 ≤ 2 ^ t := LibAccEwParam.one_le_pow 2 (by decide) t
  have hH1 : 1 ≤ (LibEulerCrit.k m + 1) * 2 ^ t := Nat.mul_le_mul (Nat.le_add_left 1 _) hT1
  have hD : 2 ^ t * n * ((LibEulerCrit.k m + 1) * 2 ^ t) + 2 ^ t * n * ((LibEulerCrit.k m + 1) * 2 ^ t) ≤ d * d := by
    refine cancel_mul (c * c) _ _ (Nat.mul_le_mul hc hc) ?_
    have e1 : c * c * (2 ^ t * n * ((LibEulerCrit.k m + 1) * 2 ^ t) + 2 ^ t * n * ((LibEulerCrit.k m + 1) * 2 ^ t))
        = (2 * n * (c * c)) * (2 ^ t * ((LibEulerCrit.k m + 1) * 2 ^ t)) := by
      generalize 2 ^ t = T; generalize LibEulerCrit.k m = K; lib_nat
    have e2 : c * c * (d * d) = (LibEulerCrit.k m + 1) * (2 ^ t * ((LibEulerCrit.k m + 1) * 2 ^ t)) := by
      have e3 : c * c * (d * d) = (c * d) * (c * d) := by lib_nat
      rw [e3, ← hcd]
      generalize 2 ^ t = T; generalize LibEulerCrit.k m = K; lib_nat
    rw [e1, e2]
    exact Nat.mul_le_mul hKn (Nat.le_refl _)
  match amp_np_bound m hp hK n t d _ hT fw y hfw hy hya hD with
  | ⟨A, hA, hu⟩ =>
    refine ⟨A, ?_, hu⟩
    refine cancel_mul (2 ^ t * ((LibEulerCrit.k m + 1) * 2 ^ t)) _ _ (Nat.mul_le_mul hT1 hH1) ?_
    have e4 : 2 ^ t * ((LibEulerCrit.k m + 1) * 2 ^ t) * ((A.length + 1) * n)
        = (A.length + 1) * (2 ^ t * n * ((LibEulerCrit.k m + 1) * 2 ^ t)) := by
      generalize 2 ^ t = T; generalize LibEulerCrit.k m = K; generalize A.length = l; lib_nat
    have e5 : 2 ^ t * ((LibEulerCrit.k m + 1) * 2 ^ t) * (LibEulerCrit.k m + 1)
        = ((LibEulerCrit.k m + 1) * 2 ^ t) * ((LibEulerCrit.k m + 1) * 2 ^ t) := by
      generalize 2 ^ t = T; generalize LibEulerCrit.k m = K; lib_nat
    rw [e4, e5]
    exact hA

end LibAccAmpParam

#print axioms LibAccAmpParam.amp_param
