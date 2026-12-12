/-
  ym/RatioGap — T45C-g1 step 48 (normalising the Wilson clustering bound): ordered-ring estimates that turn the bound
  of ym/GapWilsonZ, |2 W_d| ≤ B Z_1² + 2e with e = 4AT + 2T² and |W_1 − Z_1| ≤ T, into a bound relative to the Wilson
  normalisation W_1 = Z_N(1) itself, once the truncation error T is small:
      |2 W_d| ≤ (B + ε) W_1².
    le_of_sub     0 ≤ b − a ⇒ a ≤ b
    ratio_core    Z_1 ≥ 0, W_1 ≥ 0, |W_1 − Z_1| ≤ T, B(2W_1T + T²) + 2e ≤ εW_1² ⇒ |2W_d| ≤ (B + ε) W_1²
    small_suff    0 ≤ T ≤ δ ≤ 1, 0 ≤ μ ≤ W_1 ≤ A + 1, δ C ≤ ε μ² (C = B(2(A + 1) + 1) + 2(4A + 2))
                  ⇒ B(2W_1T + T²) + 2(4AT + 2T²) ≤ ε W_1²
-/
import ym.CombineGap

namespace RatioGap

open YMChain TMZ

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_of_sub (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have t := O.add_le_add _ _ _ _ h (O.le_refl a)
  have e1 : K.add K.zero a = a := by lib_ring
  have e2 : K.add (K.add b (K.neg a)) a = b := by lib_ring
  rw [e1, e2] at t
  exact t

/-- **the bound relative to the Wilson normalisation** -/
theorem ratio_core (B ε T W1 Z1 E2 X : R) (hB : O.le K.zero B) (hT : O.le K.zero T)
    (hW : O.le K.zero W1) (hZ : O.le K.zero Z1) (d1 : AbsLe K O T (K.add W1 (K.neg Z1)))
    (hX : AbsLe K O (K.add (K.mul B (K.mul Z1 Z1)) E2) X)
    (hs : O.le (K.add (K.mul B (K.add (K.mul (K.add K.one K.one) (K.mul W1 T)) (K.mul T T))) E2) (K.mul ε (K.mul W1 W1))) :
    AbsLe K O (K.mul (K.add B ε) (K.mul W1 W1)) X := by
  have p1 : O.le K.zero (K.add (K.add W1 T) (K.neg Z1)) := nn_eq K O _ _ (by lib_ring) d1.1
  have p2 : O.le K.zero (K.add (K.add W1 T) Z1) := nn_add K O _ _ (nn_add K O _ _ hW hT) hZ
  have q := O.mul_nonneg _ _ hB (O.mul_nonneg _ _ p1 p2)
  have r := nn_sub_of_le K O _ _ hs
  exact abs_mono K O _ _ _ hX (nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ q r))

/-- **a sufficient smallness condition on the truncation error** -/
theorem small_suff (A B ε δ μ T W1 : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (hε : O.le K.zero ε)
    (hT : O.le K.zero T) (hTδ : O.le T δ) (hδ1 : O.le δ K.one) (hμ : O.le K.zero μ) (hμW : O.le μ W1)
    (hWA : O.le W1 (K.add A K.one))
    (hC : O.le (K.mul δ (K.add (K.mul B (K.add (K.mul (K.add K.one K.one) (K.add A K.one)) K.one))
        (K.mul (K.add K.one K.one) (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) A) (K.add K.one K.one)))))
      (K.mul ε (K.mul μ μ))) :
    O.le (K.add (K.mul B (K.add (K.mul (K.add K.one K.one) (K.mul W1 T)) (K.mul T T)))
        (K.add (K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T)))
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul T T)))))
      (K.mul ε (K.mul W1 W1)) := by
  have h1 : O.le K.zero K.one := O.le_trans _ _ _ hT (O.le_trans _ _ _ hTδ hδ1)
  have h2 : O.le K.zero (K.add K.one K.one) := nn_add K O _ _ h1 h1
  have h4 : O.le K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)) := nn_add K O _ _ h2 h2
  have hT1 : O.le K.zero (K.add K.one (K.neg T)) := nn_sub_of_le K O _ _ (O.le_trans _ _ _ hTδ hδ1)
  have hAW : O.le K.zero (K.add (K.add A K.one) (K.neg W1)) := nn_sub_of_le K O _ _ hWA
  have hW : O.le K.zero W1 := O.le_trans _ _ _ hμ hμW
  -- C T − LHS = B T (2 (A + 1 − W1) + (1 − T)) + 4 T (1 − T)
  have a1 : O.le K.zero (K.mul B (K.mul T (K.add (K.mul (K.add K.one K.one) (K.add (K.add A K.one) (K.neg W1)))
      (K.add K.one (K.neg T))))) :=
    O.mul_nonneg _ _ hB (O.mul_nonneg _ _ hT (nn_add K O _ _ (O.mul_nonneg _ _ h2 hAW) hT1))
  have a2 : O.le K.zero (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul T (K.add K.one (K.neg T)))) :=
    O.mul_nonneg _ _ h4 (O.mul_nonneg _ _ hT hT1)
  -- C (δ − T) ≥ 0
  have hCn : O.le K.zero (K.add (K.mul B (K.add (K.mul (K.add K.one K.one) (K.add A K.one)) K.one))
      (K.mul (K.add K.one K.one) (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) A) (K.add K.one K.one)))) :=
    nn_add K O _ _ (O.mul_nonneg _ _ hB (nn_add K O _ _ (O.mul_nonneg _ _ h2 (nn_add K O _ _ hA h1)) h1))
      (O.mul_nonneg _ _ h2 (nn_add K O _ _ (O.mul_nonneg _ _ h4 hA) h2))
  have a3 := O.mul_nonneg _ _ hCn (nn_sub_of_le K O _ _ hTδ)
  have a4 := nn_sub_of_le K O _ _ hC
  -- ε (W1 − μ)(W1 + μ) ≥ 0
  have a5 : O.le K.zero (K.mul ε (K.mul (K.add W1 (K.neg μ)) (K.add W1 μ))) :=
    O.mul_nonneg _ _ hε (O.mul_nonneg _ _ (nn_sub_of_le K O _ _ hμW) (nn_add K O _ _ hW hμ))
  exact le_of_sub K O _ _ (nn_eq K O _ _ (by lib_ring)
    (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ a1 a2) a3) a4) a5))

end RatioGap

#print axioms RatioGap.le_of_sub
#print axioms RatioGap.ratio_core
#print axioms RatioGap.small_suff
