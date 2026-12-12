/-
  ym/HeatLow — T45, G78m route (f), part 6d(e): an exact lower bound for the even heat-product coefficient in any
  ordered ring (0 ≤ Q):
    (2p+2)² · B · W₀ ≤ 4 q² c_{2p} + (2p)² · B · W₀,
  from 4q²c_{2p} = A·W₀ − B·W₂ + X with X ≥ 0, A ≥ (2p+2)² B, W₂ ≤ (2p)² W₀.  Since (2p+2)² − (2p)² = 8p + 4 > 0 and
  B, W₀ > 0, this gives c_{2p} ≥ (8p+4) B W₀ / 4q² > 0.  Lean 4 core only, no axioms.
-/
import ym.HeatFac2
import ym.TripleE

namespace HeatLow

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatAsm HeatFac HeatFac2 MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_nn (f : Nat → R) (M : Nat) (h : ∀ m, m < M → O.le K.zero (f m)) : O.le K.zero (QBinom.sumN K f M) := by
  have := TripleE.sumN_mono_lt K O (fun _ => K.zero) f M h
  rw [sumN_zero] at this
  exact this

theorem cN_sub_nn (h1 : O.le K.zero K.one) (a b : Nat) (h : a ≤ b) :
    O.le K.zero (K.add (cN K b) (K.neg (cN K a))) := by
  match le_ex _ _ h with
  | ⟨k, hk⟩ =>
    rw [hk, cN_add, show K.add (K.add (cN K a) (cN K k)) (K.neg (cN K a)) = cN K k by
      generalize cN K a = x; generalize cN K k = y; lib_ring]
    exact SU2CharExp.cN_nn K O h1 k

theorem wgt_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (M D : Nat) (h : D ≤ M) :
    O.le K.zero (wgt K Q M D) :=
  O.mul_nonneg _ _ (cN_sub_nn K O h1 _ _ (Nat.mul_le_mul h h)) (AreaLower.pw_nn K O Q hQ h1 _)

theorem mu_nn (h1 : O.le K.zero K.one) : ∀ D, O.le K.zero (mu K D)
  | 0 => h1
  | _ + 1 => by
    have := O.add_le_add _ _ _ _ h1 h1
    rw [K.zero_add] at this
    exact this

theorem Xtr_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p r : Nat) : O.le K.zero (Xtr K Q p r) :=
  sum_nn K O _ (p + 1) (fun c hc => O.mul_nonneg _ _ (mu_nn K O h1 _) (sum_nn K O _ _ (fun t _ =>
    wgt_nn K O h1 Q hQ _ _ (by
      show 2 * c ≤ 2 * p + 2 + 2 * (r + 1 + t)
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hc))
        (Nat.le_trans (Nat.le_add_right (2 * p) 2) (Nat.le_add_right _ _))))))

theorem Aout_ge (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p T : Nat) :
    O.le (K.mul (cN K ((2 * p + 2) * (2 * p + 2))) (Bout K Q p T)) (Aout K Q p T) := by
  show O.le (K.mul _ (QBinom.sumN K _ T)) _
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ T (fun t _ => O.mul_le_mul_right _ _ _
    (SU2CharExp.cN_mono K O h1 _ _ (Nat.mul_le_mul (Nat.le_add_right (2 * p + 2) (2 * t))
      (Nat.le_add_right (2 * p + 2) (2 * t)))) (AreaLower.pw_nn K O Q hQ h1 _))

theorem W2_le (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p : Nat) :
    O.le (W2 K Q p) (K.mul (cN K (2 * p * (2 * p))) (W0 K Q p)) := by
  show O.le (QBinom.sumN K _ (p + 1)) (K.mul _ (QBinom.sumN K _ (p + 1)))
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ (p + 1) (fun c hc => by
    show O.le (K.mul (mu K (2 * c)) (K.mul (cN K (2 * c * (2 * c))) (pwR K Q (2 * c * (2 * c)))))
      (K.mul (cN K (2 * p * (2 * p))) (K.mul (mu K (2 * c)) (pwR K Q (2 * c * (2 * c)))))
    have hc' : 2 * c ≤ 2 * p := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hc)
    have := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.mul_le_mul hc' hc'))
      (O.mul_nonneg _ _ (mu_nn K O h1 (2 * c)) (AreaLower.pw_nn K O Q hQ h1 (2 * c * (2 * c))))
    rw [show K.mul (cN K (2 * c * (2 * c))) (K.mul (mu K (2 * c)) (pwR K Q (2 * c * (2 * c))))
        = K.mul (mu K (2 * c)) (K.mul (cN K (2 * c * (2 * c))) (pwR K Q (2 * c * (2 * c)))) by
      generalize cN K (2 * c * (2 * c)) = a; generalize mu K (2 * c) = b; generalize pwR K Q (2 * c * (2 * c)) = d
      lib_ring] at this
    exact this)

theorem W0_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p : Nat) : O.le K.zero (W0 K Q p) :=
  sum_nn K O _ _ (fun c _ => O.mul_nonneg _ _ (mu_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _))

theorem Bout_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p T : Nat) : O.le K.zero (Bout K Q p T) :=
  sum_nn K O _ _ (fun t _ => AreaLower.pw_nn K O Q hQ h1 _)

/-- **lower bound for the even heat-product coefficient** -/
theorem cgc_even_low (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p r : Nat) :
    O.le (K.mul (cN K ((2 * p + 2) * (2 * p + 2))) (K.mul (Bout K Q p (r + 1)) (W0 K Q p)))
      (K.add (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * p + 1 + r)) (hl K Q (2 * p + 1 + r)) (2 * p))
          (pwR K (K.mul Q Q) 2)))
        (K.mul (Bout K Q p (r + 1)) (K.mul (cN K (2 * p * (2 * p))) (W0 K Q p)))) := by
  rw [cgc_even_fac]
  have hA := O.mul_le_mul_right _ _ _ (Aout_ge K O h1 Q hQ p (r + 1)) (W0_nn K O h1 Q hQ p)
  have hW := O.mul_le_mul_right _ _ _ (W2_le K O h1 Q hQ p) (Bout_nn K O h1 Q hQ p (r + 1))
  have hX := Xtr_nn K O h1 Q hQ p r
  have hD := O.add_le_add _ _ _ _ hW (O.le_refl (K.neg (K.mul (W2 K Q p) (Bout K Q p (r + 1)))))
  have hS := O.add_le_add _ _ _ _ hA (O.add_le_add _ _ _ _ hX hD)
  generalize Aout K Q p (r + 1) = A at hA hS ⊢
  generalize Bout K Q p (r + 1) = B at hA hW hD hS ⊢
  generalize W0 K Q p = W at hA hW hD hS ⊢
  generalize W2 K Q p = V at hW hD hS ⊢
  generalize Xtr K Q p r = X at hX hS ⊢
  generalize cN K ((2 * p + 2) * (2 * p + 2)) = m at hA hS ⊢
  generalize cN K (2 * p * (2 * p)) = n at hW hD hS ⊢
  rw [show K.add (K.mul (K.mul m B) W) (K.add K.zero (K.add (K.mul V B) (K.neg (K.mul V B)))) = K.mul m (K.mul B W) by
    lib_ring] at hS
  rw [show K.add (K.mul A W) (K.add X (K.add (K.mul (K.mul n W) B) (K.neg (K.mul V B))))
    = K.add (K.add (K.add (K.mul A W) (K.neg (K.mul B V))) X) (K.mul B (K.mul n W)) by lib_ring] at hS
  exact hS

end HeatLow

#print axioms HeatLow.sum_nn
#print axioms HeatLow.cN_sub_nn
#print axioms HeatLow.wgt_nn
#print axioms HeatLow.mu_nn
#print axioms HeatLow.Xtr_nn
#print axioms HeatLow.Aout_ge
#print axioms HeatLow.W2_le
#print axioms HeatLow.W0_nn
#print axioms HeatLow.Bout_nn
#print axioms HeatLow.cgc_even_low
