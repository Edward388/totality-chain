/-
  lib/acc/AccAmpBound.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: explicit advice length. With
  code length N = 2h, agreement threshold a = h + d and pairwise agreement b = h + e, the Johnson inequality reduces to
  L·d² + h·e ≤ h² + L·h·e, so d² ≥ e·h + D gives L·D ≤ h² (list_bound). For the code of AccAmpNP
  (h = (K+1)·2^t, e = 2^t·n) this gives advice positions A with (|A|+1)·D ≤ h² whenever 2^t·n·h + D ≤ d² (amp_np_bound).
    list_bound, amp_np_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpNP

namespace LibAccAmpBound
open LibAccNWGen LibAccConcatPos LibAccJohnson1 LibAccJohnson2 LibAccAdvice LibAccEncW LibAccAmpNP LibZp

/-- **List size from the Johnson inequality.** -/
theorem list_bound (L h d e D : Nat)
    (hj : L * (2 * ((h + d) * (h + d))) + L * ((2 * h) * (2 * h)) + (2 * h) * (h + e)
      ≤ (2 * h) * (2 * h) + L * ((2 * h) * (h + e)) + L * (2 * (2 * h) * (h + d)))
    (hD : e * h + D ≤ d * d) : L * D ≤ h * h := by
  have e1 : L * (2 * ((h + d) * (h + d))) + L * ((2 * h) * (2 * h)) + (2 * h) * (h + e)
      = 2 * (L * (d * d) + h * e) + (6 * (L * (h * h)) + 4 * (L * (h * d)) + 2 * (h * h)) := by lib_nat
  have e2 : (2 * h) * (2 * h) + L * ((2 * h) * (h + e)) + L * (2 * (2 * h) * (h + d))
      = 2 * (h * h + L * (h * e)) + (6 * (L * (h * h)) + 4 * (L * (h * d)) + 2 * (h * h)) := by lib_nat
  rw [e1, e2] at hj
  have h1 := cancel_mul 2 _ _ (Nat.le_succ 1) (cancel_add _ _ _ hj)
  have h2 : L * (e * h + D) ≤ L * (d * d) := Nat.mul_le_mul (Nat.le_refl L) hD
  have h3 : (L * D + h * e) + L * (h * e) ≤ h * h + L * (h * e) := by
    have e3 : (L * D + h * e) + L * (h * e) = L * (e * h + D) + h * e := by lib_nat
    rw [e3]
    exact Nat.le_trans (Nat.add_le_add_right h2 _) h1
  exact Nat.le_trans (Nat.le_add_right _ _) (cancel_add _ _ _ h3)

/-- **AmpNP with an explicit advice length.** -/
theorem amp_np_bound (m : Nat) (hp : Prime1 (LibEulerCrit.k m)) (hK : 2 ≤ LibEulerCrit.k m + 1) (n t d D : Nat)
    (hT : LibEulerCrit.k m + 1 ≤ 2 ^ (t + 1)) (fw y : List Bool)
    (hfw : fw.length = 2 * ((LibEulerCrit.k m + 1) * 2 ^ t)) (hy : y.length = n)
    (hya : (LibEulerCrit.k m + 1) * 2 ^ t + d ≤ agr (encA (LibEulerCrit.k m) t y) fw)
    (hD : 2 ^ t * n * ((LibEulerCrit.k m + 1) * 2 ^ t) + D ≤ d * d) :
    ∃ A : List Nat, (A.length + 1) * D ≤ ((LibEulerCrit.k m + 1) * 2 ^ t) * ((LibEulerCrit.k m + 1) * 2 ^ t) ∧
      ∀ z, z.length = n → (LibEulerCrit.k m + 1) * 2 ^ t + d ≤ agr (encA (LibEulerCrit.k m) t z) fw →
        agreeOn A y z = true → z = y := by
  have hfw' : fw.length = (LibEulerCrit.k m + 1) * 2 ^ (t + 1) := by
    rw [hfw]; show 2 * ((LibEulerCrit.k m + 1) * 2 ^ t) = (LibEulerCrit.k m + 1) * (2 ^ t * 2)
    generalize 2 ^ t = c; generalize LibEulerCrit.k m = K; lib_nat
  have hb : 2 ^ t * (LibEulerCrit.k m + 1 + n) ≤ ((LibEulerCrit.k m + 1) * 2 ^ t + 2 ^ t * n) + 1 := by
    have e : 2 ^ t * (LibEulerCrit.k m + 1 + n) = (LibEulerCrit.k m + 1) * 2 ^ t + 2 ^ t * n := by
      generalize 2 ^ t = c; generalize LibEulerCrit.k m = K; lib_nat
    rw [e]; exact Nat.le_succ _
  have ha : fw.length ≤ 2 * ((LibEulerCrit.k m + 1) * 2 ^ t + d) := by
    rw [hfw]; exact Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_add_right _ _)
  match amp_np m hp hK n t _ _ hT hb fw y hfw' ha hy hya with
  | ⟨A, L, hAL, hj, hu⟩ =>
    refine ⟨A, ?_, hu⟩
    rw [hfw] at hj
    have hl := list_bound L ((LibEulerCrit.k m + 1) * 2 ^ t) d (2 ^ t * n) D hj (by
      have e : 2 ^ t * n * ((LibEulerCrit.k m + 1) * 2 ^ t) = 2 ^ t * n * ((LibEulerCrit.k m + 1) * 2 ^ t) := rfl
      exact e ▸ hD)
    exact Nat.le_trans (Nat.mul_le_mul hAL (Nat.le_refl D)) hl

end LibAccAmpBound

#print axioms LibAccAmpBound.list_bound
#print axioms LibAccAmpBound.amp_np_bound
