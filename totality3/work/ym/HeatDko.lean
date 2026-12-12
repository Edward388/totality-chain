/-
  ym/HeatDko — T45, G78m route (f), part 6f-C (odd side): an explicit D for the odd → even ratio (p = k+J, 0 ≤ Q ≤ 1):
    D′ = (2p+3)²V₀ − (2k+1)²V₀ − 2Q^{(2k+3)²}·2(2k+3)²,
  admissible once 2·4Q^{4(2k+3)} ≤ 1 (HeatV2.To_two), and V₀ ≤ D′ once (2k+1)² + 2(2k+3)² + 1 ≤ (2p+3)²
  (V₀ ≥ 2Q ≥ 2Q^{(2k+3)²}); so D′ > 0 when Q ≠ 0.  Lean 4 core only, no axioms.
-/
import ym.HeatDk

namespace HeatDko

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatW2 HeatV2 HeatXtr HeatAx

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Dko (Q : R) (k J : Nat) : R :=
  K.add (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (V0 K Q (k + J)))
    (K.neg (K.add (K.mul (cN K ((2 * k + 1) * (2 * k + 1))) (V0 K Q (k + J)))
      (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (K.mul (two K) (cN K ((2 * k + 3) * (2 * k + 3))))))))

theorem Dko_ok (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k J : Nat)
    (hρ : O.le (K.mul (two K) (K.mul (cN K 4) (pwR K Q (4 * (2 * k + 3))))) K.one) :
    O.le (K.add (Dko K Q k J) (K.add (K.mul (cN K ((2 * k + 1) * (2 * k + 1))) (V0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (To K Q k J)))))
      (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (V0 K Q (k + J))) := by
  have ht := To_two K O h1 Q hQ0 k J hρ
  have hq := O.mul_nonneg _ _ (two_nn K O h1) (AreaLower.pw_nn K O Q hQ0 h1 ((2 * k + 3) * (2 * k + 3)))
  have s := O.mul_le_mul_right _ _ _ ht hq
  unfold Dko
  generalize To K Q k J = T at s ⊢
  generalize two K = t at s hq ⊢
  generalize pwR K Q ((2 * k + 3) * (2 * k + 3)) = q at s hq ⊢
  generalize cN K ((2 * k + 3) * (2 * k + 3)) = c at s ⊢
  generalize K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (V0 K Q (k + J)) = MW
  generalize K.mul (cN K ((2 * k + 1) * (2 * k + 1))) (V0 K Q (k + J)) = NW
  have s2 := O.add_le_add _ _ _ _ s (O.le_refl (K.add MW (K.neg (K.mul t (K.mul q (K.mul t c))))))
  rw [show K.add (K.mul T (K.mul t q)) (K.add MW (K.neg (K.mul t (K.mul q (K.mul t c)))))
        = K.add (K.add MW (K.neg (K.add NW (K.mul t (K.mul q (K.mul t c)))))) (K.add NW (K.mul t (K.mul q T))) by lib_ring,
    show K.add (K.mul (K.mul t c) (K.mul t q)) (K.add MW (K.neg (K.mul t (K.mul q (K.mul t c))))) = MW by lib_ring] at s2
  exact s2

theorem V0_ge (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p : Nat) :
    O.le (K.mul (two K) (K.mul K.one Q)) (V0 K Q p) := by
  show O.le _ (QBinom.sumN K _ (p + 1))
  rw [ThetaDup2.sumN_front]
  have h := O.add_le_add _ _ _ _ (O.le_refl (K.mul (two K) (K.mul K.one Q)))
    (TripleE.sumN_nn K O (fun i => K.mul (mu K (2 * (i + 1) + 1)) (pwR K Q ((2 * (i + 1) + 1) * (2 * (i + 1) + 1))))
      (fun i => O.mul_nonneg _ _ (HeatW2.mu_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _)) p)
  rw [DetChain.add_zero'] at h
  exact h

/-- **V₀ ≤ D′ from a natural-number condition** -/
theorem Dko_ge (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat)
    (hN : (2 * k + 1) * (2 * k + 1) + 2 * ((2 * k + 3) * (2 * k + 3)) + 1 ≤ (2 * (k + J) + 3) * (2 * (k + J) + 3)) :
    O.le (V0 K Q (k + J)) (Dko K Q k J) := by
  obtain ⟨e, he⟩ := LibNatSub.le_ex hN
  have hV := V0_ge K O h1 Q hQ0 (k + J)
  have hV0 := HeatOddB.V0_nn K O h1 Q hQ0 (k + J)
  have hq1 : O.le (pwR K Q ((2 * k + 3) * (2 * k + 3))) (K.mul K.one Q) :=
    ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ 1 (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _)))
  have c2 : cN K 2 = two K := by
    show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
    lib_ring
  have ht := two_nn K O h1
  have hc := SU2CharExp.cN_nn K O h1 ((2 * k + 3) * (2 * k + 3))
  have hE := SU2CharExp.cN_nn K O h1 e
  unfold Dko
  rw [he, SU2Char.cN_add K _ e, SU2Char.cN_add K _ 1, SU2Char.cN_add K _ (2 * ((2 * k + 3) * (2 * k + 3))),
    SU2CharExp.cN_mul K 2, SU2CharExp.cN_one K, c2]
  generalize V0 K Q (k + J) = V at hV hV0 ⊢
  generalize cN K ((2 * k + 1) * (2 * k + 1)) = A
  generalize cN K ((2 * k + 3) * (2 * k + 3)) = c at hc ⊢
  generalize cN K e = E at hE ⊢
  generalize pwR K Q ((2 * k + 3) * (2 * k + 3)) = q at hq1 ⊢
  generalize two K = t at ht hV ⊢
  generalize K.mul K.one Q = Q' at hq1 hV
  -- X = t·(q·(t·c)) ≤ V·(t·c)
  have hx1 := O.mul_le_mul_right _ _ _ hq1 (O.mul_nonneg _ _ ht (O.mul_nonneg _ _ ht hc))
  have hx2 := O.mul_le_mul_right _ _ _ hV (O.mul_nonneg _ _ ht hc)
  rw [show K.mul Q' (K.mul t (K.mul t c)) = K.mul (K.mul t Q') (K.mul t c) by lib_ring] at hx1
  have hX := O.le_trans _ _ _ hx1 hx2
  have hEV := O.mul_nonneg _ _ hE hV0
  have U := O.add_le_add _ _ _ _ (O.le_refl V) (O.add_le_add _ _ _ _ hEV hX)
  have U2 := O.add_le_add _ _ _ _ U (O.le_refl (K.neg (K.mul q (K.mul t (K.mul t c)))))
  rw [show K.add (K.add V (K.add K.zero (K.mul q (K.mul t (K.mul t c))))) (K.neg (K.mul q (K.mul t (K.mul t c)))) = V by lib_ring,
    show K.add (K.add V (K.add (K.mul E V) (K.mul V (K.mul t c)))) (K.neg (K.mul q (K.mul t (K.mul t c))))
      = K.add (K.mul (K.add (K.add (K.add A (K.mul t c)) K.one) E) V)
          (K.neg (K.add (K.mul A V) (K.mul t (K.mul q (K.mul t c))))) by lib_ring] at U2
  exact U2

theorem Dko_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQne : Q ≠ K.zero) (k J : Nat)
    (hN : (2 * k + 1) * (2 * k + 1) + 2 * ((2 * k + 3) * (2 * k + 3)) + 1 ≤ (2 * (k + J) + 3) * (2 * (k + J) + 3)) :
    Dko K Q k J ≠ K.zero := fun e => by
  have h := O.le_trans _ _ _ (V0_ge K O h1 Q hQ0 (k + J)) (Dko_ge K O h1 Q hQ0 hQ1 k J hN)
  rw [e] at h
  have hQQ : O.le Q (K.mul (two K) (K.mul K.one Q)) := by
    have h2 := O.add_le_add _ _ _ _ (O.le_refl Q) hQ0
    rw [DetChain.add_zero', show K.add Q Q = K.mul (two K) (K.mul K.one Q) by
      show K.add Q Q = K.mul (K.add K.one K.one) (K.mul K.one Q); lib_ring] at h2
    exact h2
  exact hQne (O.le_antisymm _ _ (O.le_trans _ _ _ hQQ h) hQ0)

theorem Dko_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat)
    (hN : (2 * k + 1) * (2 * k + 1) + 2 * ((2 * k + 3) * (2 * k + 3)) + 1 ≤ (2 * (k + J) + 3) * (2 * (k + J) + 3)) :
    O.le K.zero (Dko K Q k J) :=
  O.le_trans _ _ _ (HeatOddB.V0_nn K O h1 Q hQ0 (k + J)) (Dko_ge K O h1 Q hQ0 hQ1 k J hN)

/-- **odd → even LR pair with the explicit D′** -/
theorem lr_odd_even_k (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQne : Q ≠ K.zero) (k J r : Nat) (hpr : k + J + 1 ≤ r + 2)
    (hN : (2 * k + 1) * (2 * k + 1) + 2 * ((2 * k + 3) * (2 * k + 3)) + 1 ≤ (2 * (k + J) + 3) * (2 * (k + J) + 3))
    (hρ : O.le (K.mul (two K) (K.mul (cN K 4) (pwR K Q (4 * (2 * k + 3))))) K.one)
    (a b : R) (ha : O.le K.zero a)
    (hc : O.le (K.mul (K.mul (K.add (K.mul (cN K ((2 * (k + J) + 4) * (2 * (k + J) + 4))) (pwR K Q (4 * (k + J) + 7))) (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (K.mul (cN K 4) (pwR K (rho K Q (k + J + 1)) (r + 1))))) (K.add (V0 K Q (k + J)) K.one)) a) (K.mul (Dko K Q k J) b)) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r)) (2 * (k + J + 1))) (pwR K (K.mul Q Q) 2))) a) (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + 1 + r)) (hl K Q (2 * (k + J + 1) + 1 + r)) (2 * (k + J) + 1)) (pwR K (K.mul Q Q) 2))) b) :=
  HeatLR1.lr_odd_even K O h1 h10 Q hQ hQ1 k J r hpr (Dko K Q k J) (Dko_nn K O h1 Q hQ hQ1 k J hN)
    (Dko_ok K O h1 Q hQ k J hρ) a b ha (Dko_ne K O h1 h10 Q hQ hQ1 hQne k J hN) hc

end HeatDko

#print axioms HeatDko.Dko_ok
#print axioms HeatDko.V0_ge
#print axioms HeatDko.Dko_ge
#print axioms HeatDko.Dko_ne
#print axioms HeatDko.Dko_nn
#print axioms HeatDko.lr_odd_even_k
