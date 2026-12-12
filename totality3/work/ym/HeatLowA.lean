/-
  ym/HeatLowA — T45, G78m route (f), part 6e(i): the even coefficient bounded below through the outer moment A
  (m·B ≤ A, Aout_ge), with the window second moment cut at k (HeatW2); p = k + J, m = (2p+2)², 0 ≤ Q ≤ 1:
    A · m · W₀ ≤ m · 4q²c_{2p} + A · (2k)² · W₀ + A · E,   E = 2 Q^{(2k+2)²} Tl(k, J).
  So m · 4q²c_{2p} ≥ A · ((m − (2k)²) W₀ − E): the same factor A as in the odd upper bound (TailAB, HeatOddB).
  Lean 4 core only, no axioms.
-/
import ym.HeatLowK
import ym.HeatUp

namespace HeatLowA

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatAsm HeatFac HeatFac2 MigdalCone
  HeatLow HeatW2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **even coefficient, lower bound through A** -/
theorem cgc_even_lowA (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J r : Nat) :
    O.le (K.mul (Aout K Q (k + J) (r + 1)) (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (W0 K Q (k + J))))
      (K.add (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2)))
          (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J) + 1 + r)) (hl K Q (2 * (k + J) + 1 + r)) (2 * (k + J)))
            (pwR K (K.mul Q Q) 2))))
        (K.add (K.mul (Aout K Q (k + J) (r + 1)) (K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J))))
          (K.mul (Aout K Q (k + J) (r + 1))
            (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)))))) := by
  rw [cgc_even_fac]
  have hB := Aout_ge K O h1 Q hQ (k + J) (r + 1)
  have hA0 := O.le_trans _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (Bout_nn K O h1 Q hQ (k + J) (r + 1))) hB
  have h1' := O.mul_le_mul_right _ _ _ hB (HeatUp.W2_nn K O h1 Q hQ (k + J))
  have h2' := O.mul_le_mul_right _ _ _ (W2_split K O h1 Q hQ hQ1 k J) hA0
  have h3' := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (Xtr_nn K O h1 Q hQ (k + J) r)
  have S := O.add_le_add _ _ _ _ h1' (O.add_le_add _ _ _ _ h2' h3')
  generalize Aout K Q (k + J) (r + 1) = A at hB hA0 h1' h2' S ⊢
  generalize Bout K Q (k + J) (r + 1) = B at hB h1' S ⊢
  generalize W0 K Q (k + J) = W at h2' S ⊢
  generalize W2 K Q (k + J) = V at h1' h2' S ⊢
  generalize Xtr K Q (k + J) r = X at h3' S ⊢
  generalize K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)) = E at h2' S ⊢
  generalize cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2)) = m at hB h1' h3' S ⊢
  generalize cN K (2 * k * (2 * k)) = n at h2' S ⊢
  have T := O.add_le_add _ _ _ _ S (O.le_refl
    (K.add (K.mul A (K.mul m W)) (K.neg (K.add (K.mul (K.mul m B) V) (K.add (K.mul V A) K.zero)))))
  rw [show K.add (K.add (K.mul (K.mul m B) V) (K.add (K.mul V A) K.zero))
        (K.add (K.mul A (K.mul m W)) (K.neg (K.add (K.mul (K.mul m B) V) (K.add (K.mul V A) K.zero))))
      = K.mul A (K.mul m W) by lib_ring,
    show K.add (K.add (K.mul A V) (K.add (K.mul (K.add (K.mul n W) E) A) (K.mul m X)))
        (K.add (K.mul A (K.mul m W)) (K.neg (K.add (K.mul (K.mul m B) V) (K.add (K.mul V A) K.zero))))
      = K.add (K.mul m (K.add (K.add (K.mul A W) (K.neg (K.mul B V))) X))
          (K.add (K.mul A (K.mul n W)) (K.mul A E)) by lib_ring] at T
  exact T

end HeatLowA

#print axioms HeatLowA.cgc_even_lowA
