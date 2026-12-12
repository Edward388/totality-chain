/-
  ym/HeatRatio — T45, G78m route (f), part 6e(k): the neighbour ratio of the heat-product coefficients at one common
  truncation L = 2p+2+r (p = k+J, 0 ≤ Q ≤ 1), in cross-multiplied form: for any D ≥ 0 with D + (2k)²W₀ + E ≤ (2p+2)²W₀,
    (4q²c_{2p+1}) · D ≤ (2p+3)² Q^{4p+5} (W₀ + 1) · (4q²c_{2p}) + X′ · D,
  i.e. c_{2p+1}/c_{2p} ≤ (2p+3)² Q^{4p+5} (W₀+1)/D + X′/(4q²c_{2p}).  Odd side HeatUpA (A with r+1 terms), even side
  HeatLowA (A with r+2 terms), A monotone in the number of terms.  Lean 4 core only, no axioms.
-/
import ym.HeatUpA

namespace HeatRatio

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatW2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem Aout_mono (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p T : Nat) :
    O.le (Aout K Q p T) (Aout K Q p (T + 1)) := by
  show O.le (Aout K Q p T) (K.add (Aout K Q p T) (K.mul (cN K (Mt p T * Mt p T)) (pwR K Q (Mt p T * Mt p T))))
  have h := O.add_le_add _ _ _ _ (O.le_refl (Aout K Q p T))
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (Mt p T * Mt p T)) (AreaLower.pw_nn K O Q hQ h1 (Mt p T * Mt p T)))
  rw [DetChain.add_zero'] at h
  exact h

/-- the ordered-ring algebra of the ratio step -/
theorem alg (m co ce D A1 A2 Z W1 X n W E : R) (hm0 : O.le K.zero m) (hmne : m ≠ K.zero) (hD0 : O.le K.zero D)
    (hZ : O.le K.zero Z) (hW1 : O.le K.zero W1) (hA1 : O.le A1 A2) (hA20 : O.le K.zero A2)
    (ho : O.le (K.mul m co) (K.add (K.mul (K.mul Z A1) W1) (K.mul m X)))
    (he : O.le (K.mul A2 (K.mul m W)) (K.add (K.mul m ce) (K.add (K.mul A2 (K.mul n W)) (K.mul A2 E))))
    (hD : O.le (K.add D (K.add (K.mul n W) E)) (K.mul m W)) :
    O.le (K.mul co D) (K.add (K.mul (K.mul Z W1) ce) (K.mul X D)) := by
  have s1 := O.mul_le_mul_right _ _ _ hD hA20
  rw [show K.mul (K.mul m W) A2 = K.mul A2 (K.mul m W) by lib_ring] at s1
  have s2 := O.add_le_add _ _ _ _ (O.le_trans _ _ _ s1 he) (O.le_refl (K.neg (K.mul A2 (K.add (K.mul n W) E))))
  rw [show K.add (K.mul (K.add D (K.add (K.mul n W) E)) A2) (K.neg (K.mul A2 (K.add (K.mul n W) E))) = K.mul A2 D by lib_ring,
    show K.add (K.add (K.mul m ce) (K.add (K.mul A2 (K.mul n W)) (K.mul A2 E))) (K.neg (K.mul A2 (K.add (K.mul n W) E)))
      = K.mul m ce by lib_ring] at s2
  have s4 := O.mul_le_mul_right _ _ _ ho hD0
  have hZWD := O.mul_nonneg _ _ (O.mul_nonneg _ _ hZ hW1) hD0
  have s5 := O.mul_le_mul_right _ _ _ hA1 hZWD
  have s6 := O.mul_le_mul_right _ _ _ s2 (O.mul_nonneg _ _ hZ hW1)
  have s7 := O.add_le_add _ _ _ _ (O.le_trans _ _ _ s5 (by
      rw [show K.mul A2 (K.mul (K.mul Z W1) D) = K.mul (K.mul A2 D) (K.mul Z W1) by lib_ring]; exact s6))
    (O.le_refl (K.mul (K.mul m X) D))
  rw [show K.add (K.mul A1 (K.mul (K.mul Z W1) D)) (K.mul (K.mul m X) D)
      = K.mul (K.add (K.mul (K.mul Z A1) W1) (K.mul m X)) D by lib_ring,
    show K.add (K.mul (K.mul m ce) (K.mul Z W1)) (K.mul (K.mul m X) D)
      = K.mul (K.add (K.mul (K.mul Z W1) ce) (K.mul X D)) m by lib_ring] at s7
  have s8 := O.le_trans _ _ _ s4 s7
  rw [show K.mul (K.mul m co) D = K.mul (K.mul co D) m by lib_ring] at s8
  exact O.pos_cancel _ _ _ hm0 hmne s8

/-- **neighbour ratio, cross-multiplied** -/
theorem cgc_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k J r : Nat) (D : R) (hD0 : O.le K.zero D)
    (hD : O.le (K.add D (K.add (K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)))))
      (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (W0 K Q (k + J)))) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J) + 1))
          (pwR K (K.mul Q Q) 2))) D)
      (K.add (K.mul (K.mul (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (pwR K Q (4 * (k + J) + 5)))
            (K.add (W0 K Q (k + J)) K.one))
          (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J)))
            (pwR K (K.mul Q Q) 2))))
        (K.mul (Xo K Q (k + J) r) D)) := by
  have ho := HeatUpA.cgc_odd_upA K O h1 Q hQ hQ1 (k + J) r
  have he := HeatLowA.cgc_even_lowA K O h1 Q hQ hQ1 k J (r + 1)
  rw [show 2 * (k + J) + 1 + (r + 1) = 2 * (k + J + 1) + r by lib_nat] at he
  rw [show K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (K.mul (pwR K Q (4 * (k + J) + 5)) (Aout K Q (k + J) (r + 1)))
    = K.mul (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (pwR K Q (4 * (k + J) + 5))) (Aout K Q (k + J) (r + 1))
    by lib_ring] at ho
  have hmp := SU2CharExp.pos_of_ge_one K O h1 h10 ((2 * (k + J) + 2) * (2 * (k + J) + 2))
    (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _)))
  have hZ := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 ((2 * (k + J) + 3) * (2 * (k + J) + 3)))
    (AreaLower.pw_nn K O Q hQ h1 (4 * (k + J) + 5))
  have hW1 := O.add_le_add _ _ _ _ (HeatLow.W0_nn K O h1 Q hQ (k + J)) h1
  rw [DetChain.add_zero'] at hW1
  have hA20 := O.le_trans _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (HeatLow.Bout_nn K O h1 Q hQ (k + J) (r + 1 + 1)))
    (HeatLow.Aout_ge K O h1 Q hQ (k + J) (r + 1 + 1))
  exact alg K O _ _ _ _ _ _ _ _ _ _ _ _ hmp.1 hmp.2 hD0 hZ hW1 (Aout_mono K O h1 Q hQ (k + J) (r + 1)) hA20 ho he hD

end HeatRatio

#print axioms HeatRatio.Aout_mono
#print axioms HeatRatio.alg
#print axioms HeatRatio.cgc_ratio
