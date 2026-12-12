/-
  ym/HeatRatioO — T45, G78m route (f), part 6e(o): the odd → even neighbour ratio (p = k+J, 0 ≤ Q ≤ 1).
    odd lower through A′:  A′·m′·V₀ ≤ m′·4q²c_{2p+1} + A′·(2k+1)²·V₀ + A′·E′,   m′ = (2p+3)², E′ = 2Q^{(2k+3)²}To
    tails:                 (2p+3)²·A_{p+1}(T) ≤ (2p+4)²·Q^{4p+7}·A′_p(T)
    ratio (one truncation L = 2p+3+r): for D ≥ 0 with D + (2k+1)²V₀ + E′ ≤ m′V₀,
      (4q²c_{2p+2})·D ≤ (2p+4)² Q^{4p+7} (V₀+1)·(4q²c_{2p+1}) + X·D.
  Lean 4 core only, no axioms.
-/
import ym.HeatV2
import ym.HeatW0V0

namespace HeatRatioO

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatW2 HeatV2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **odd coefficient, lower bound through A′** -/
theorem cgc_odd_lowA (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J r : Nat) :
    O.le (K.mul (Ao K Q (k + J) (r + 1)) (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (V0 K Q (k + J))))
      (K.add (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3)))
          (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J) + 1))
            (pwR K (K.mul Q Q) 2))))
        (K.add (K.mul (Ao K Q (k + J) (r + 1)) (K.mul (cN K ((2 * k + 1) * (2 * k + 1))) (V0 K Q (k + J))))
          (K.mul (Ao K Q (k + J) (r + 1))
            (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (To K Q k J)))))) := by
  rw [cgc_odd_fac]
  have hB := Ao_ge K O h1 Q hQ (k + J) (r + 1)
  have hA0 := O.le_trans _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (Bo_nn K O h1 Q hQ (k + J) (r + 1))) hB
  have h1' := O.mul_le_mul_right _ _ _ hB (V2_nn K O h1 Q hQ (k + J))
  have h2' := O.mul_le_mul_right _ _ _ (V2_split K O h1 Q hQ hQ1 k J) hA0
  have h3' := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (Xo_nn K O h1 Q hQ (k + J) r)
  have S := O.add_le_add _ _ _ _ h1' (O.add_le_add _ _ _ _ h2' h3')
  generalize Ao K Q (k + J) (r + 1) = A at hB hA0 h1' h2' S ⊢
  generalize Bo K Q (k + J) (r + 1) = B at hB h1' S ⊢
  generalize V0 K Q (k + J) = W at h2' S ⊢
  generalize V2 K Q (k + J) = V at h1' h2' S ⊢
  generalize Xo K Q (k + J) r = X at h3' S ⊢
  generalize K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (To K Q k J)) = E at h2' S ⊢
  generalize cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3)) = m at hB h1' h3' S ⊢
  generalize cN K ((2 * k + 1) * (2 * k + 1)) = n at h2' S ⊢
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

theorem nat_key (p t : Nat) :
    (2 * p + 3) * (2 * p + 3) * ((2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t))
      ≤ (2 * p + 4) * (2 * p + 4) * ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)) := by
  have h : (2 * p + 3) * (2 * (p + 1) + 2 + 2 * t) ≤ (2 * p + 4) * (2 * p + 3 + 2 * t) := by
    rw [show (2 * p + 4) * (2 * p + 3 + 2 * t) = (2 * p + 3) * (2 * (p + 1) + 2 + 2 * t) + 2 * t by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := Nat.mul_le_mul h h
  rw [show (2 * p + 3) * (2 * (p + 1) + 2 + 2 * t) * ((2 * p + 3) * (2 * (p + 1) + 2 + 2 * t))
      = (2 * p + 3) * (2 * p + 3) * ((2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t)) by lib_nat,
    show (2 * p + 4) * (2 * p + 3 + 2 * t) * ((2 * p + 4) * (2 * p + 3 + 2 * t))
      = (2 * p + 4) * (2 * p + 4) * ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)) by lib_nat] at h2
  exact h2

theorem exp_key (p t : Nat) :
    4 * p + 7 + (2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t) ≤ (2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t) := by
  rw [show (2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t)
    = 4 * p + 7 + (2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t) + 4 * t by lib_nat]
  exact Nat.le_add_right _ _

/-- **next even tail against the odd tail** -/
theorem Aout_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p T : Nat) :
    O.le (K.mul (cN K ((2 * p + 3) * (2 * p + 3))) (Aout K Q (p + 1) T))
      (K.mul (cN K ((2 * p + 4) * (2 * p + 4))) (K.mul (pwR K Q (4 * p + 7)) (Ao K Q p T))) := by
  show O.le (K.mul _ (QBinom.sumN K _ T)) (K.mul _ (K.mul _ (QBinom.sumN K _ T)))
  rw [← QBinom.sumN_mul, ← QBinom.sumN_mul, ← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ T (fun t _ => by
    show O.le (K.mul (cN K ((2 * p + 3) * (2 * p + 3))) (K.mul (cN K ((2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t)))
        (pwR K Q ((2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t)))))
      (K.mul (cN K ((2 * p + 4) * (2 * p + 4))) (K.mul (pwR K Q (4 * p + 7))
        (K.mul (cN K ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t))) (pwR K Q ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t))))))
    have hc := SU2CharExp.cN_mono K O h1 _ _ (nat_key p t)
    have hq := ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (exp_key p t)
    rw [GKS.pwR_add K Q (4 * p + 7)] at hq
    rw [SU2CharExp.cN_mul K ((2 * p + 3) * (2 * p + 3)) ((2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t)),
      SU2CharExp.cN_mul K ((2 * p + 4) * (2 * p + 4)) ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t))] at hc
    have hx0 := AreaLower.pw_nn K O Q hQ0 h1 ((2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t))
    have hc0 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 ((2 * p + 4) * (2 * p + 4)))
      (SU2CharExp.cN_nn K O h1 ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)))
    have s1 := O.mul_le_mul_right _ _ _ hc hx0
    have s2 := O.mul_le_mul_right _ _ _ hq hc0
    generalize cN K ((2 * p + 3) * (2 * p + 3)) = a at s1 s2 ⊢
    generalize cN K ((2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t)) = b at s1 s2 ⊢
    generalize cN K ((2 * p + 4) * (2 * p + 4)) = c at s1 s2 ⊢
    generalize cN K ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)) = d at s1 s2 ⊢
    generalize pwR K Q ((2 * (p + 1) + 2 + 2 * t) * (2 * (p + 1) + 2 + 2 * t)) = x at s1 s2 ⊢
    generalize pwR K Q (4 * p + 7) = y at s1 s2 ⊢
    generalize pwR K Q ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)) = z at s1 s2 ⊢
    have e1 : K.mul a (K.mul b x) = K.mul (K.mul a b) x := by lib_ring
    have e2 : K.mul c (K.mul y (K.mul d z)) = K.mul (K.mul y z) (K.mul c d) := by lib_ring
    rw [e1, e2]
    exact O.le_trans _ _ _ s1 (by
      have e3 : K.mul (K.mul c d) x = K.mul x (K.mul c d) := K.mul_comm _ _
      rw [e3]; exact s2))

theorem Ao_mono (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p T : Nat) :
    O.le (Ao K Q p T) (Ao K Q p (T + 1)) := by
  show O.le (Ao K Q p T) (K.add (Ao K Q p T) (K.mul (cN K (Mo p T * Mo p T)) (pwR K Q (Mo p T * Mo p T))))
  have h := O.add_le_add _ _ _ _ (O.le_refl (Ao K Q p T))
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (Mo p T * Mo p T)) (AreaLower.pw_nn K O Q hQ h1 (Mo p T * Mo p T)))
  rw [DetChain.add_zero'] at h
  exact h

/-- **odd → even neighbour ratio, cross-multiplied** -/
theorem cgc_ratio_o (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k J r : Nat) (D : R) (hD0 : O.le K.zero D)
    (hD : O.le (K.add D (K.add (K.mul (cN K ((2 * k + 1) * (2 * k + 1))) (V0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (To K Q k J)))))
      (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (V0 K Q (k + J)))) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r))
          (2 * (k + J + 1))) (pwR K (K.mul Q Q) 2))) D)
      (K.add (K.mul (K.mul (K.mul (cN K ((2 * (k + J) + 4) * (2 * (k + J) + 4))) (pwR K Q (4 * (k + J) + 7)))
            (K.add (V0 K Q (k + J)) K.one))
          (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r))
            (2 * (k + J) + 1)) (pwR K (K.mul Q Q) 2))))
        (K.mul (Xtr K Q (k + J + 1) r) D)) := by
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
  exact HeatRatio.alg K O _ _ _ _ _ _ _ _ _ _ _ _ hmp.1 hmp.2 hD0 hZ hW1 (Ao_mono K O h1 Q hQ (k + J) (r + 1)) hA20 ho hl' hD

end HeatRatioO

#print axioms HeatRatioO.cgc_odd_lowA
#print axioms HeatRatioO.nat_key
#print axioms HeatRatioO.exp_key
#print axioms HeatRatioO.Aout_le
#print axioms HeatRatioO.Ao_mono
#print axioms HeatRatioO.cgc_ratio_o
