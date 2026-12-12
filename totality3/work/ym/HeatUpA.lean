/-
  ym/HeatUpA — T45, G78m route (f), part 6e(j): the odd coefficient bounded above through the even outer moment A
  (0 ≤ Q ≤ 1, m = (2p+2)²):
    m · 4q²c_{2p+1} ≤ (2p+3)² Q^{4p+5} · A · (W₀ + 1) + m · X′,
  from 4q²c_{2p+1} ≤ A′V₀ + X′ (HeatOddB), V₀ ≤ W₀ + 1 (HeatV0W0), m·A′ ≤ (2p+3)² Q^{4p+5} A (TailAB).
  Lean 4 core only, no axioms.
-/
import ym.HeatV0W0
import ym.HeatLowA

namespace HeatUpA

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **odd coefficient, upper bound through A** -/
theorem cgc_odd_upA (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (p r : Nat) :
    O.le (K.mul (cN K ((2 * p + 2) * (2 * p + 2)))
        (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (p + 1) + r)) (hl K Q (2 * (p + 1) + r)) (2 * p + 1))
          (pwR K (K.mul Q Q) 2))))
      (K.add (K.mul (K.mul (cN K ((2 * p + 3) * (2 * p + 3))) (K.mul (pwR K Q (4 * p + 5)) (Aout K Q p (r + 1))))
          (K.add (W0 K Q p) K.one))
        (K.mul (cN K ((2 * p + 2) * (2 * p + 2))) (Xo K Q p r))) := by
  have hc := cgc_odd_up K O h1 Q hQ p r
  have hAo0 := O.le_trans _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (Bo_nn K O h1 Q hQ p (r + 1)))
    (Ao_ge K O h1 Q hQ p (r + 1))
  have s1 := O.mul_le_mul_right _ _ _ (HeatV0W0.V0_le K O h1 Q hQ hQ1 p) hAo0
  have hW1 := O.add_le_add _ _ _ _ (HeatLow.W0_nn K O h1 Q hQ p) h1
  rw [DetChain.add_zero'] at hW1
  have ht := O.mul_le_mul_right _ _ _ (TailAB.Ao_le K O h1 Q hQ hQ1 p (r + 1)) hW1
  have hm0 := SU2CharExp.cN_nn K O h1 ((2 * p + 2) * (2 * p + 2))
  generalize K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (p + 1) + r)) (hl K Q (2 * (p + 1) + r)) (2 * p + 1))
    (pwR K (K.mul Q Q) 2)) = c at hc ⊢
  generalize Ao K Q p (r + 1) = A' at hc hAo0 s1 ht ⊢
  generalize V0 K Q p = V at hc s1 ⊢
  generalize Xo K Q p r = X at hc ⊢
  generalize K.add (W0 K Q p) K.one = W at s1 hW1 ht ⊢
  generalize cN K ((2 * p + 2) * (2 * p + 2)) = m at ht hm0 ⊢
  generalize K.mul (cN K ((2 * p + 3) * (2 * p + 3))) (K.mul (pwR K Q (4 * p + 5)) (Aout K Q p (r + 1))) = Z at ht ⊢
  have t1 := O.add_le_add _ _ _ _ s1 (O.le_refl X)
  rw [show K.add (K.mul V A') X = K.add (K.mul A' V) X by lib_ring] at t1
  have hm := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ hc t1) hm0
  rw [show K.mul (K.add (K.mul W A') X) m = K.add (K.mul (K.mul m A') W) (K.mul m X) by lib_ring,
    show K.mul c m = K.mul m c by lib_ring] at hm
  exact O.le_trans _ _ _ hm (O.add_le_add _ _ _ _ ht (O.le_refl _))

end HeatUpA

#print axioms HeatUpA.cgc_odd_upA
