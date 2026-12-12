/-
  ym/HeatLR1 — T45, G78m route (f), part 6f-B: the neighbour ratios of HeatRatioX/XO in likelihood-ratio pair form.
  Generic: co·D ≤ Λ·ce, ce ≥ 0, a ≥ 0, D > 0 and Λ·a ≤ D·b give co·a ≤ ce·b.  So for any target pair (a, b) = (h_n, h_{n+1})
  (e.g. the heat list at another q′), one explicit inequality Λ_n·h_n ≤ D_n·h_{n+1} gives c_{n+1}·h_n ≤ c_n·h_{n+1}.
  Lean 4 core only, no axioms.
-/
import ym.HeatRatioXO
import ym.WMass

namespace HeatLR1

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatW2 HeatV2 HeatXtr HeatAx

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem hl_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (L : Nat) : ∀ k, O.le K.zero (co K (hl K Q L) k) := by
  intro k
  cases Nat.lt_or_ge k L with
  | inl h =>
    rw [co_hl K Q L k h]
    exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ hQ hQ) h1 _)
  | inr h =>
    rw [ThetaDup2.co_ge' K (hl K Q L) k (by rw [len_hl]; exact h)]
    exact O.le_refl _

theorem c4_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (L n : Nat) :
    O.le K.zero (K.mul (cN K 4) (K.mul (cgc K (hl K Q L) (hl K Q L) n) (pwR K (K.mul Q Q) 2))) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (O.mul_nonneg _ _
    (WMass.cgc_nn0 K O h1 _ _ (hl_nn K O h1 Q hQ L) (hl_nn K O h1 Q hQ L) n)
    (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ hQ hQ) h1 2))

/-- **ratio → LR pair** -/
theorem lr_of_ratio (co ce D Λ a b : R) (hD0 : O.le K.zero D) (hDne : D ≠ K.zero) (hce : O.le K.zero ce)
    (ha : O.le K.zero a) (hr : O.le (K.mul co D) (K.mul Λ ce)) (hc : O.le (K.mul Λ a) (K.mul D b)) :
    O.le (K.mul co a) (K.mul ce b) := by
  have s1 := O.mul_le_mul_right _ _ _ hr ha
  have s2 := O.mul_le_mul_right _ _ _ hc hce
  rw [show K.mul (K.mul Λ ce) a = K.mul (K.mul Λ a) ce by lib_ring] at s1
  have s3 := O.le_trans _ _ _ s1 s2
  rw [show K.mul (K.mul co D) a = K.mul (K.mul co a) D by lib_ring,
    show K.mul (K.mul D b) ce = K.mul (K.mul ce b) D by lib_ring] at s3
  exact O.pos_cancel _ _ _ hD0 hDne s3

/-- **even → odd, LR pair form** -/
theorem lr_even_odd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k J r : Nat) (hpr : k + J ≤ r + 2) (D : R) (hD0 : O.le K.zero D)
    (hD : O.le (K.add D (K.add (K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)))))
      (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (W0 K Q (k + J))))
    (a b : R) (ha : O.le K.zero a) (hDne : D ≠ K.zero)
    (hc : O.le (K.mul (K.mul (K.add (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (pwR K Q (4 * (k + J) + 5))) (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (K.mul (cN K 4) (pwR K (rho K Q (k + J)) (r + 1))))) (K.add (W0 K Q (k + J)) K.one)) a) (K.mul D b)) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J) + 1)) (pwR K (K.mul Q Q) 2))) a) (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J))) (pwR K (K.mul Q Q) 2))) b) :=
  lr_of_ratio K O _ _ _ _ a b hD0 hDne (c4_nn K O h1 Q hQ _ _) ha
    (HeatRatioX.cgc_ratio_abs K O h1 h10 Q hQ hQ1 k J r hpr D hD0 hD) hc

/-- **odd → even, LR pair form** -/
theorem lr_odd_even (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k J r : Nat) (hpr : k + J + 1 ≤ r + 2) (D : R) (hD0 : O.le K.zero D)
    (hD : O.le (K.add D (K.add (K.mul (cN K ((2 * k + 1) * (2 * k + 1))) (V0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (To K Q k J)))))
      (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (V0 K Q (k + J))))
    (a b : R) (ha : O.le K.zero a) (hDne : D ≠ K.zero)
    (hc : O.le (K.mul (K.mul (K.add (K.mul (cN K ((2 * (k + J) + 4) * (2 * (k + J) + 4))) (pwR K Q (4 * (k + J) + 7))) (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (K.mul (cN K 4) (pwR K (rho K Q (k + J + 1)) (r + 1))))) (K.add (V0 K Q (k + J)) K.one)) a) (K.mul D b)) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r)) (2 * (k + J + 1))) (pwR K (K.mul Q Q) 2))) a) (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r)) (2 * (k + J) + 1)) (pwR K (K.mul Q Q) 2))) b) :=
  lr_of_ratio K O _ _ _ _ a b hD0 hDne (c4_nn K O h1 Q hQ _ _) ha
    (HeatRatioXO.cgc_ratio_abs_o K O h1 h10 Q hQ hQ1 k J r hpr D hD0 hD) hc

end HeatLR1

#print axioms HeatLR1.hl_nn
#print axioms HeatLR1.c4_nn
#print axioms HeatLR1.lr_of_ratio
#print axioms HeatLR1.lr_even_odd
#print axioms HeatLR1.lr_odd_even
