/-
  ym/HeatRatioX — T45, G78m route (f), part 6e(s): the even → odd neighbour ratio with the truncation extra absorbed
  (p = k+J, L = 2p+2+r, p ≤ r+2, 0 ≤ Q ≤ 1, ρ = 4Q^{8p+12}): for D ≥ 0 with D + (2k)²W₀ + E ≤ (2p+2)²W₀,
    (4q²c_{2p+1}) · D ≤ ((2p+3)² Q^{4p+5} + (2p+2)² · 4ρ^{r+1}) (W₀ + 1) · (4q²c_{2p}).
  X′ ≤ Axo·V₀ (HeatXo), Axo ≤ 4·Ax (odd moment ≤ 4 × even moment below it), Ax ≤ ρ^{r+1} A_p(p) (HeatAx),
  A_p(p) ≤ A_p(r+2), V₀ ≤ W₀ + 1.  Lean 4 core only, no axioms.
-/
import ym.HeatAx

namespace HeatRatioX

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatW2 HeatXtr HeatXo HeatAx

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nat_sq (p s : Nat) : (2 * p + 3 + 2 * s) * (2 * p + 3 + 2 * s) ≤ 4 * (Mt p s * Mt p s) := by
  show (2 * p + 3 + 2 * s) * (2 * p + 3 + 2 * s) ≤ 4 * ((2 * p + 2 + 2 * s) * (2 * p + 2 + 2 * s))
  have h : 2 * p + 3 + 2 * s ≤ 2 * (2 * p + 2 + 2 * s) := by
    rw [show 2 * (2 * p + 2 + 2 * s) = (2 * p + 3 + 2 * s) + (2 * p + 1 + 2 * s) by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := Nat.mul_le_mul h h
  rw [show 2 * (2 * p + 2 + 2 * s) * (2 * (2 * p + 2 + 2 * s)) = 4 * ((2 * p + 2 + 2 * s) * (2 * p + 2 + 2 * s)) by lib_nat] at h2
  exact h2

theorem nat_exp (p s : Nat) : Mt p s * Mt p s ≤ (2 * p + 3 + 2 * s) * (2 * p + 3 + 2 * s) := by
  show (2 * p + 2 + 2 * s) * (2 * p + 2 + 2 * s) ≤ (2 * p + 3 + 2 * s) * (2 * p + 3 + 2 * s)
  have h : 2 * p + 2 + 2 * s ≤ 2 * p + 3 + 2 * s := by
    rw [show 2 * p + 3 + 2 * s = (2 * p + 2 + 2 * s) + 1 by lib_nat]; exact Nat.le_add_right _ _
  exact Nat.mul_le_mul h h

/-- odd far moments ≤ 4 × even far moments -/
theorem Axo_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p r : Nat) :
    O.le (Axo K Q p r) (K.mul (cN K 4) (Ax K Q p r)) := by
  show O.le (QBinom.sumN K _ p) (K.mul _ (QBinom.sumN K _ p))
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ p (fun t _ => by
    show O.le (K.mul (cN K ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))))
        (pwR K Q ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t)))))
      (K.mul (cN K 4) (K.mul (cN K (Mt p (r + 1 + t) * Mt p (r + 1 + t))) (pwR K Q (Mt p (r + 1 + t) * Mt p (r + 1 + t)))))
    have hc := SU2CharExp.cN_mono K O h1 _ _ (nat_sq p (r + 1 + t))
    rw [SU2CharExp.cN_mul K 4] at hc
    have hq := ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (nat_exp p (r + 1 + t))
    have s1 := O.mul_le_mul_right _ _ _ hc (AreaLower.pw_nn K O Q hQ0 h1 ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))))
    have s2 := O.mul_le_mul_right _ _ _ hq (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (SU2CharExp.cN_nn K O h1 (Mt p (r + 1 + t) * Mt p (r + 1 + t))))
    generalize cN K ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))) = b at s1 ⊢
    generalize pwR K Q ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))) = x at s1 s2 ⊢
    generalize cN K 4 = f at s1 s2 ⊢
    generalize cN K (Mt p (r + 1 + t) * Mt p (r + 1 + t)) = c at s1 s2 ⊢
    generalize pwR K Q (Mt p (r + 1 + t) * Mt p (r + 1 + t)) = z at s2 ⊢
    rw [show K.mul (K.mul f c) x = K.mul x (K.mul f c) by lib_ring] at s1
    rw [show K.mul f (K.mul c z) = K.mul z (K.mul f c) by lib_ring]
    exact O.le_trans _ _ _ s1 s2)

/-- the algebra with the extra absorbed -/
theorem alg2 (m co ce D A1 A2 Z W1 X n W E κ : R) (hm0 : O.le K.zero m) (hmne : m ≠ K.zero) (hD0 : O.le K.zero D)
    (hZ : O.le K.zero Z) (hW1 : O.le K.zero W1) (hA1 : O.le A1 A2) (hA20 : O.le K.zero A2) (hκ : O.le K.zero κ)
    (hX : O.le X (K.mul (K.mul κ A2) W1))
    (ho : O.le (K.mul m co) (K.add (K.mul (K.mul Z A1) W1) (K.mul m X)))
    (he : O.le (K.mul A2 (K.mul m W)) (K.add (K.mul m ce) (K.add (K.mul A2 (K.mul n W)) (K.mul A2 E))))
    (hD : O.le (K.add D (K.add (K.mul n W) E)) (K.mul m W)) :
    O.le (K.mul co D) (K.mul (K.mul (K.add Z (K.mul m κ)) W1) ce) := by
  have s1 := O.mul_le_mul_right _ _ _ hD hA20
  rw [show K.mul (K.mul m W) A2 = K.mul A2 (K.mul m W) by lib_ring] at s1
  have s2 := O.add_le_add _ _ _ _ (O.le_trans _ _ _ s1 he) (O.le_refl (K.neg (K.mul A2 (K.add (K.mul n W) E))))
  rw [show K.add (K.mul (K.add D (K.add (K.mul n W) E)) A2) (K.neg (K.mul A2 (K.add (K.mul n W) E))) = K.mul A2 D by lib_ring,
    show K.add (K.add (K.mul m ce) (K.add (K.mul A2 (K.mul n W)) (K.mul A2 E))) (K.neg (K.mul A2 (K.add (K.mul n W) E)))
      = K.mul m ce by lib_ring] at s2
  -- m·co·D ≤ (Z A1 W1 + m X) D ≤ (Z A2 W1 + m κ A2 W1) D = (Z + mκ) W1 (A2 D) ≤ (Z + mκ) W1 m ce
  have s4 := O.mul_le_mul_right _ _ _ ho hD0
  have t1 := O.mul_le_mul_right _ _ _ hA1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ hZ hW1) hD0)
  have t2 := O.mul_le_mul_right _ _ _ hX (O.mul_nonneg _ _ hm0 hD0)
  have t3 := O.add_le_add _ _ _ _ t1 t2
  rw [show K.add (K.mul A1 (K.mul (K.mul Z W1) D)) (K.mul X (K.mul m D))
      = K.mul (K.add (K.mul (K.mul Z A1) W1) (K.mul m X)) D by lib_ring,
    show K.add (K.mul A2 (K.mul (K.mul Z W1) D)) (K.mul (K.mul (K.mul κ A2) W1) (K.mul m D))
      = K.mul (K.mul A2 D) (K.mul (K.add Z (K.mul m κ)) W1) by lib_ring] at t3
  have hc : O.le K.zero (K.mul (K.add Z (K.mul m κ)) W1) := by
    have h := O.add_le_add _ _ _ _ hZ (O.mul_nonneg _ _ hm0 hκ)
    rw [DetChain.add_zero'] at h
    exact O.mul_nonneg _ _ h hW1
  have t4 := O.mul_le_mul_right _ _ _ s2 hc
  have s8 := O.le_trans _ _ _ s4 (O.le_trans _ _ _ t3 t4)
  rw [show K.mul (K.mul m co) D = K.mul (K.mul co D) m by lib_ring,
    show K.mul (K.mul m ce) (K.mul (K.add Z (K.mul m κ)) W1) = K.mul (K.mul (K.mul (K.add Z (K.mul m κ)) W1) ce) m by
      lib_ring] at s8
  exact O.pos_cancel _ _ _ hm0 hmne s8

/-- **even → odd ratio with the truncation extra absorbed** -/
theorem cgc_ratio_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k J r : Nat) (hpr : k + J ≤ r + 2) (D : R) (hD0 : O.le K.zero D)
    (hD : O.le (K.add D (K.add (K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)))))
      (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (W0 K Q (k + J)))) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J) + 1))
          (pwR K (K.mul Q Q) 2))) D)
      (K.mul (K.mul (K.add (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (pwR K Q (4 * (k + J) + 5)))
            (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (K.mul (cN K 4) (pwR K (rho K Q (k + J)) (r + 1)))))
          (K.add (W0 K Q (k + J)) K.one))
        (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J)))
          (pwR K (K.mul Q Q) 2)))) := by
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
  have hκ := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (AreaLower.pw_nn K O _ (rho_nn K O h1 Q hQ (k + J)) h1 (r + 1))
  -- X′ ≤ (4 ρ^{r+1} A₂)(W₀+1)
  have hX : O.le (Xo K Q (k + J) r)
      (K.mul (K.mul (K.mul (cN K 4) (pwR K (rho K Q (k + J)) (r + 1))) (Aout K Q (k + J) (r + 1 + 1))) (K.add (W0 K Q (k + J)) K.one)) := by
    have x1 := Xo_le K O h1 Q hQ (k + J) r
    have hAxo0 : O.le K.zero (Axo K Q (k + J) r) :=
      TripleE.sumN_nn K O _ (fun _ => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _)) _
    have x2 := O.mul_le_mul_right _ _ _ (HeatV0W0.V0_le K O h1 Q hQ hQ1 (k + J)) hAxo0
    have x3 := Axo_le K O h1 Q hQ hQ1 (k + J) r
    have x4 := Ax_le K O h1 Q hQ hQ1 (k + J) r
    have x5 := HeatXtr.sumN_len K O (fA K Q (k + J)) (fA_nn K O h1 Q hQ (k + J)) (k + J) (r + 1 + 1) hpr
    have hf : QBinom.sumN K (fA K Q (k + J)) (k + J) = Aout K Q (k + J) (k + J) := rfl
    have hf2 : QBinom.sumN K (fA K Q (k + J)) (r + 1 + 1) = Aout K Q (k + J) (r + 1 + 1) := rfl
    rw [hf, hf2] at x5
    have hpw := AreaLower.pw_nn K O _ (rho_nn K O h1 Q hQ (k + J)) h1 (r + 1)
    have x6 := O.le_trans _ _ _ x4 (by
      have := O.mul_le_mul_right _ _ _ x5 hpw
      rw [K.mul_comm (Aout K Q (k + J) (k + J)), K.mul_comm (Aout K Q (k + J) (r + 1 + 1))] at this
      exact this)
    have x7 := O.le_trans _ _ _ x3 (by
      have := O.mul_le_mul_right _ _ _ x6 (SU2CharExp.cN_nn K O h1 4)
      rw [K.mul_comm (Ax K Q (k + J) r)] at this
      exact this)
    have x8 := O.mul_le_mul_right _ _ _ x7 hW1
    rw [K.mul_comm (V0 K Q (k + J)), K.mul_comm (K.add (W0 K Q (k + J)) K.one) (Axo K Q (k + J) r)] at x2
    have x9 := O.le_trans _ _ _ x1 (O.le_trans _ _ _ (by
      rw [K.mul_comm (Axo K Q (k + J) r) (V0 K Q (k + J))] at x2
      rw [K.mul_comm (Axo K Q (k + J) r) (V0 K Q (k + J))]
      exact x2) x8)
    generalize Xo K Q (k + J) r = X at x9 ⊢
    generalize cN K 4 = f at x9 ⊢
    generalize pwR K (rho K Q (k + J)) (r + 1) = w at x9 ⊢
    generalize Aout K Q (k + J) (r + 1 + 1) = A at x9 ⊢
    generalize K.add (W0 K Q (k + J)) K.one = W1 at x9 ⊢
    rw [show K.mul (K.mul (K.mul w A) f) W1 = K.mul (K.mul (K.mul f w) A) W1 by lib_ring] at x9
    exact x9
  exact alg2 K O _ _ _ _ _ _ _ _ _ _ _ _ _ hmp.1 hmp.2 hD0 hZ hW1 (HeatRatio.Aout_mono K O h1 Q hQ (k + J) (r + 1)) hA20
    hκ hX ho he hD

end HeatRatioX

#print axioms HeatRatioX.nat_sq
#print axioms HeatRatioX.nat_exp
#print axioms HeatRatioX.Axo_le
#print axioms HeatRatioX.alg2
#print axioms HeatRatioX.cgc_ratio_abs
