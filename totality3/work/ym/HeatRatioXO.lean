/-
  ym/HeatRatioXO — T45, G78m route (f), part 6e(t): the odd → even neighbour ratio with the truncation extra absorbed
  (p = k+J, L = 2p+3+r, p+1 ≤ r+2, 0 ≤ Q ≤ 1, ρ′ = 4Q^{8p+20}): for D ≥ 0 with D + (2k+1)²V₀ + E′ ≤ (2p+3)²V₀,
    (4q²c_{2p+2}) · D ≤ ((2p+4)² Q^{4p+7} + (2p+3)² · 4ρ′^{r+1}) (V₀ + 1) · (4q²c_{2p+1}).
  X ≤ Ax_{p+1}·W₀(p+1) (HeatXtr), Ax_{p+1} ≤ ρ′^{r+1} A_{p+1}(p+1) (HeatAx), A_{p+1}(T) ≤ 4 A′_p(T) (even moment ≤ 4 × odd
  moment below it), A′_p(p+1) ≤ A′_p(r+2), W₀(p+1) ≤ V₀ + 1.  Lean 4 core only, no axioms.
-/
import ym.HeatRatioX

namespace HeatRatioXO

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatW2 HeatV2 HeatXtr HeatAx
  HeatRatioO

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nat_sq (p t : Nat) : Mt (p + 1) t * Mt (p + 1) t ≤ 4 * (Mo p t * Mo p t) := by
  show (2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t) ≤ 4 * ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t))
  have h : 2 * (p + 1) + 2 + 2 * t ≤ 2 * (2 * p + 3 + 2 * t) := by
    rw [show 2 * (2 * p + 3 + 2 * t) = (2 * (p + 1) + 2 + 2 * t) + (2 * p + 2 + 2 * t) by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := Nat.mul_le_mul h h
  rw [show 2 * (2 * p + 3 + 2 * t) * (2 * (2 * p + 3 + 2 * t)) = 4 * ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)) by lib_nat] at h2
  exact h2

theorem nat_exp (p t : Nat) : Mo p t * Mo p t ≤ Mt (p + 1) t * Mt (p + 1) t := by
  show (2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t) ≤ (2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t)
  have h : 2 * p + 3 + 2 * t ≤ 2 * (p + 1) + 2 + 2 * t := by
    rw [show 2 * (p + 1) + 2 + 2 * t = (2 * p + 3 + 2 * t) + 1 by lib_nat]; exact Nat.le_add_right _ _
  exact Nat.mul_le_mul h h

/-- next even moments ≤ 4 × odd moments -/
theorem Aout_le4 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p T : Nat) :
    O.le (Aout K Q (p + 1) T) (K.mul (cN K 4) (Ao K Q p T)) := by
  show O.le (QBinom.sumN K _ T) (K.mul _ (QBinom.sumN K _ T))
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ T (fun t _ => by
    show O.le (K.mul (cN K (Mt (p + 1) t * Mt (p + 1) t)) (pwR K Q (Mt (p + 1) t * Mt (p + 1) t)))
      (K.mul (cN K 4) (K.mul (cN K (Mo p t * Mo p t)) (pwR K Q (Mo p t * Mo p t))))
    have hc := SU2CharExp.cN_mono K O h1 _ _ (nat_sq p t)
    rw [SU2CharExp.cN_mul K 4] at hc
    have hq := ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (nat_exp p t)
    have s1 := O.mul_le_mul_right _ _ _ hc (AreaLower.pw_nn K O Q hQ0 h1 (Mt (p + 1) t * Mt (p + 1) t))
    have s2 := O.mul_le_mul_right _ _ _ hq (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (SU2CharExp.cN_nn K O h1 (Mo p t * Mo p t)))
    generalize cN K (Mt (p + 1) t * Mt (p + 1) t) = b at s1 ⊢
    generalize pwR K Q (Mt (p + 1) t * Mt (p + 1) t) = x at s1 s2 ⊢
    generalize cN K 4 = f at s1 s2 ⊢
    generalize cN K (Mo p t * Mo p t) = c at s1 s2 ⊢
    generalize pwR K Q (Mo p t * Mo p t) = z at s2 ⊢
    rw [show K.mul (K.mul f c) x = K.mul x (K.mul f c) by lib_ring] at s1
    rw [show K.mul f (K.mul c z) = K.mul z (K.mul f c) by lib_ring]
    exact O.le_trans _ _ _ s1 s2)

/-- **odd → even ratio with the truncation extra absorbed** -/
theorem cgc_ratio_abs_o (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k J r : Nat) (hpr : k + J + 1 ≤ r + 2) (D : R) (hD0 : O.le K.zero D)
    (hD : O.le (K.add D (K.add (K.mul (cN K ((2 * k + 1) * (2 * k + 1))) (V0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (To K Q k J)))))
      (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (V0 K Q (k + J)))) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r))
          (2 * (k + J + 1))) (pwR K (K.mul Q Q) 2))) D)
      (K.mul (K.mul (K.add (K.mul (cN K ((2 * (k + J) + 4) * (2 * (k + J) + 4))) (pwR K Q (4 * (k + J) + 7)))
            (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (K.mul (cN K 4) (pwR K (rho K Q (k + J + 1)) (r + 1)))))
          (K.add (V0 K Q (k + J)) K.one))
        (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r))
          (2 * (k + J) + 1)) (pwR K (K.mul Q Q) 2)))) := by
  have hu := HeatUp.cgc_even_up K O h1 Q hQ (k + J + 1) r
  have hl' := cgc_odd_lowA K O h1 Q hQ hQ1 k J (r + 1)
  rw [show 2 * (k + J + 1) + (r + 1) = 2 * (k + J + 1) + 1 + r by lib_nat] at hl'
  have hA1 := O.le_trans _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (HeatLow.Bout_nn K O h1 Q hQ (k + J + 1) (r + 1)))
    (HeatLow.Aout_ge K O h1 Q hQ (k + J + 1) (r + 1))
  have hW := O.mul_le_mul_right _ _ _ (HeatW0V0.W0_succ_le K O h1 Q hQ hQ1 (k + J)) hA1
  rw [K.mul_comm (W0 K Q (k + J + 1)), K.mul_comm (K.add (V0 K Q (k + J)) K.one)] at hW
  have hmp := SU2CharExp.pos_of_ge_one K O h1 h10 ((2 * (k + J) + 3) * (2 * (k + J) + 3))
    (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _)))
  have hW1 := O.add_le_add _ _ _ _ (HeatOddB.V0_nn K O h1 Q hQ (k + J)) h1
  rw [DetChain.add_zero'] at hW1
  have ht := O.mul_le_mul_right _ _ _ (Aout_le K O h1 Q hQ hQ1 (k + J) (r + 1)) hW1
  have hZ := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 ((2 * (k + J) + 4) * (2 * (k + J) + 4)))
    (AreaLower.pw_nn K O Q hQ h1 (4 * (k + J) + 7))
  have hA20 := O.le_trans _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (Bo_nn K O h1 Q hQ (k + J) (r + 1 + 1)))
    (Ao_ge K O h1 Q hQ (k + J) (r + 1 + 1))
  -- odd-side input of HeatRatio.alg: m·c_e ≤ (Z·A′)·(V₀+1) + m·X
  have ho : O.le (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3)))
        (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r))
          (2 * (k + J + 1))) (pwR K (K.mul Q Q) 2))))
      (K.add (K.mul (K.mul (K.mul (cN K ((2 * (k + J) + 4) * (2 * (k + J) + 4))) (pwR K Q (4 * (k + J) + 7)))
          (Ao K Q (k + J) (r + 1))) (K.add (V0 K Q (k + J)) K.one))
        (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (Xtr K Q (k + J + 1) r))) := by
    have t1 := O.le_trans _ _ _ hu (O.add_le_add _ _ _ _ hW (O.le_refl (Xtr K Q (k + J + 1) r)))
    have hm := O.mul_le_mul_right _ _ _ t1 hmp.1
    generalize K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r))
      (2 * (k + J + 1))) (pwR K (K.mul Q Q) 2)) = c at hm ⊢
    generalize Aout K Q (k + J + 1) (r + 1) = A1 at hm ht ⊢
    generalize Ao K Q (k + J) (r + 1) = A' at ht ⊢
    generalize K.add (V0 K Q (k + J)) K.one = W1 at hm ht ⊢
    generalize Xtr K Q (k + J + 1) r = X at hm ⊢
    generalize cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3)) = m at hm ht ⊢
    generalize cN K ((2 * (k + J) + 4) * (2 * (k + J) + 4)) = z at ht ⊢
    generalize pwR K Q (4 * (k + J) + 7) = y at ht ⊢
    rw [show K.mul (K.add (K.mul A1 W1) X) m = K.add (K.mul (K.mul m A1) W1) (K.mul m X) by lib_ring,
      show K.mul c m = K.mul m c by lib_ring] at hm
    rw [show K.mul (K.mul z (K.mul y A')) W1 = K.mul (K.mul (K.mul z y) A') W1 by lib_ring] at ht
    exact O.le_trans _ _ _ hm (O.add_le_add _ _ _ _ ht (O.le_refl _))
  have hκ := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (AreaLower.pw_nn K O _ (rho_nn K O h1 Q hQ (k + J + 1)) h1 (r + 1))
  -- X ≤ (4 ρ′^{r+1} A′₂)(V₀+1)
  have hX : O.le (Xtr K Q (k + J + 1) r)
      (K.mul (K.mul (K.mul (cN K 4) (pwR K (rho K Q (k + J + 1)) (r + 1))) (Ao K Q (k + J) (r + 1 + 1))) (K.add (V0 K Q (k + J)) K.one)) := by
    have x1 := Xtr_le K O h1 Q hQ (k + J + 1) r
    have hAx0 : O.le K.zero (Ax K Q (k + J + 1) r) :=
      TripleE.sumN_nn K O _ (fun _ => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _)) _
    have x2 := O.mul_le_mul_right _ _ _ (HeatW0V0.W0_succ_le K O h1 Q hQ hQ1 (k + J)) hAx0
    have x4 := Ax_le K O h1 Q hQ hQ1 (k + J + 1) r
    have x3 := Aout_le4 K O h1 Q hQ hQ1 (k + J) (k + J + 1)
    have hAo : ∀ t, O.le K.zero (K.mul (cN K (Mo (k + J) t * Mo (k + J) t)) (pwR K Q (Mo (k + J) t * Mo (k + J) t))) :=
      fun t => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _)
    have x5 := HeatXtr.sumN_len K O _ hAo (k + J + 1) (r + 1 + 1) hpr
    have hf : QBinom.sumN K (fun t => K.mul (cN K (Mo (k + J) t * Mo (k + J) t)) (pwR K Q (Mo (k + J) t * Mo (k + J) t))) (k + J + 1)
      = Ao K Q (k + J) (k + J + 1) := rfl
    have hf2 : QBinom.sumN K (fun t => K.mul (cN K (Mo (k + J) t * Mo (k + J) t)) (pwR K Q (Mo (k + J) t * Mo (k + J) t))) (r + 1 + 1)
      = Ao K Q (k + J) (r + 1 + 1) := rfl
    rw [hf, hf2] at x5
    have hpw := AreaLower.pw_nn K O _ (rho_nn K O h1 Q hQ (k + J + 1)) h1 (r + 1)
    have x6 := O.le_trans _ _ _ x3 (by
      have := O.mul_le_mul_right _ _ _ x5 (SU2CharExp.cN_nn K O h1 4)
      rw [K.mul_comm (Ao K Q (k + J) (k + J + 1)), K.mul_comm (Ao K Q (k + J) (r + 1 + 1))] at this
      exact this)
    have x7 := O.le_trans _ _ _ x4 (by
      have := O.mul_le_mul_right _ _ _ x6 hpw
      rw [K.mul_comm (Aout K Q (k + J + 1) (k + J + 1))] at this
      exact this)
    have hW1 := O.add_le_add _ _ _ _ (HeatOddB.V0_nn K O h1 Q hQ (k + J)) h1
    rw [DetChain.add_zero'] at hW1
    have x8 := O.mul_le_mul_right _ _ _ x7 hW1
    rw [K.mul_comm (W0 K Q (k + J + 1)), K.mul_comm (K.add (V0 K Q (k + J)) K.one) (Ax K Q (k + J + 1) r)] at x2
    have x9 := O.le_trans _ _ _ x1 (O.le_trans _ _ _ x2 x8)
    generalize Xtr K Q (k + J + 1) r = X at x9 ⊢
    generalize cN K 4 = f at x9 ⊢
    generalize pwR K (rho K Q (k + J + 1)) (r + 1) = w at x9 ⊢
    generalize Ao K Q (k + J) (r + 1 + 1) = A at x9 ⊢
    generalize K.add (V0 K Q (k + J)) K.one = W1 at x9 ⊢
    rw [show K.mul (K.mul (K.mul f A) w) W1 = K.mul (K.mul (K.mul f w) A) W1 by lib_ring] at x9
    exact x9
  exact HeatRatioX.alg2 K O _ _ _ _ _ _ _ _ _ _ _ _ _ hmp.1 hmp.2 hD0 hZ hW1 (Ao_mono K O h1 Q hQ (k + J) (r + 1)) hA20
    hκ hX ho hl' hD

end HeatRatioXO

#print axioms HeatRatioXO.nat_sq
#print axioms HeatRatioXO.nat_exp
#print axioms HeatRatioXO.Aout_le4
#print axioms HeatRatioXO.cgc_ratio_abs_o
