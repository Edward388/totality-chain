/-
  ym/HeatDk — T45, G78m route (f), part 6f-C: a natural-number condition for the explicit D of HeatRatioK.
    (2k)² + 4(2k+2)² + 1 ≤ (2p+2)²  (p = k+J, 0 ≤ Q ≤ 1)  ⇒  1 ≤ Dk,
  since W₀ ≥ 1 and Q^{(2k+2)²} ≤ 1.  Hence Dk ≥ 0 and Dk ≠ 0, and the even → odd LR pair holds with D = Dk.
  Lean 4 core only, no axioms.
-/
import ym.HeatLR1
import lib.NatSub

namespace HeatDk

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatW2 HeatV2 HeatXtr HeatAx

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem W0_ge_one (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) : ∀ p, O.le K.one (W0 K Q p)
  | 0 => by
    have e : W0 K Q 0 = K.one := by
      show K.add K.zero (K.mul K.one K.one) = K.one
      lib_ring
    rw [e]; exact O.le_refl _
  | p + 1 => by
    have ih := W0_ge_one h1 Q hQ p
    show O.le K.one (K.add (W0 K Q p) (K.mul (mu K (2 * (p + 1))) (pwR K Q (2 * (p + 1) * (2 * (p + 1))))))
    have h := O.add_le_add _ _ _ _ ih (O.mul_nonneg (mu K (2 * (p + 1))) (pwR K Q (2 * (p + 1) * (2 * (p + 1))))
      (HeatW2.mu_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _))
    rw [DetChain.add_zero'] at h
    exact h

/-- **Dk ≥ 1 from a natural-number condition** -/
theorem Dk_ge_one (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat)
    (hN : 2 * k * (2 * k) + 4 * ((2 * k + 2) * (2 * k + 2)) + 1 ≤ (2 * (k + J) + 2) * (2 * (k + J) + 2)) :
    O.le K.one (HeatRatioK.Dk K Q k J) := by
  obtain ⟨e, he⟩ := LibNatSub.le_ex hN
  have hW := W0_ge_one K O h1 Q hQ0 (k + J)
  have hq1 : O.le (pwR K Q ((2 * k + 2) * (2 * k + 2))) K.one := ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ 0 (Nat.zero_le _)
  have c4 : cN K 4 = K.mul (two K) (two K) := by
    show K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) = K.mul (K.add K.one K.one) (K.add K.one K.one)
    lib_ring
  have ht := two_nn K O h1
  have hc := SU2CharExp.cN_nn K O h1 ((2 * k + 2) * (2 * k + 2))
  have hE := SU2CharExp.cN_nn K O h1 e
  unfold HeatRatioK.Dk
  rw [show 2 * (k + 1) = 2 * k + 2 by lib_nat, he, SU2Char.cN_add K _ e, SU2Char.cN_add K _ 1,
    SU2Char.cN_add K _ (4 * ((2 * k + 2) * (2 * k + 2))), SU2CharExp.cN_mul K 4, SU2CharExp.cN_one K, c4]
  generalize W0 K Q (k + J) = W at hW ⊢
  generalize cN K (2 * k * (2 * k)) = A
  generalize cN K ((2 * k + 2) * (2 * k + 2)) = c at hc ⊢
  generalize cN K e = E at hE ⊢
  generalize pwR K Q ((2 * k + 2) * (2 * k + 2)) = q at hq1 ⊢
  generalize two K = t at ht ⊢
  have hX : O.le K.zero (K.add (K.add (K.mul (K.mul t t) c) K.one) E) := by
    have h := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ ht ht) hc) h1) hE
    rw [DetChain.add_zero', DetChain.add_zero'] at h
    exact h
  have s1 := O.mul_le_mul_right _ _ _ hW hX
  have s2 := O.mul_le_mul_right _ _ _ hq1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ ht ht) hc)
  have T := O.add_le_add _ _ _ _ s1 s2
  have U := O.add_le_add _ _ _ _ T (O.le_refl (K.add (K.neg (K.mul q (K.mul (K.mul t t) c)))
    (K.neg (K.mul K.one (K.mul (K.mul t t) c)))))
  rw [show K.add (K.add (K.mul K.one (K.add (K.add (K.mul (K.mul t t) c) K.one) E)) (K.mul q (K.mul (K.mul t t) c)))
        (K.add (K.neg (K.mul q (K.mul (K.mul t t) c))) (K.neg (K.mul K.one (K.mul (K.mul t t) c))))
      = K.add K.one E by lib_ring,
    show K.add (K.add (K.mul W (K.add (K.add (K.mul (K.mul t t) c) K.one) E)) (K.mul K.one (K.mul (K.mul t t) c)))
        (K.add (K.neg (K.mul q (K.mul (K.mul t t) c))) (K.neg (K.mul K.one (K.mul (K.mul t t) c))))
      = K.add (K.mul (K.add (K.add (K.add A (K.mul (K.mul t t) c)) K.one) E) W)
          (K.neg (K.add (K.mul A W) (K.mul t (K.mul q (K.mul t c))))) by lib_ring] at U
  have V := O.add_le_add _ _ _ _ (O.le_refl K.one) hE
  rw [DetChain.add_zero'] at V
  exact O.le_trans _ _ _ V U

theorem Dk_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat)
    (hN : 2 * k * (2 * k) + 4 * ((2 * k + 2) * (2 * k + 2)) + 1 ≤ (2 * (k + J) + 2) * (2 * (k + J) + 2)) :
    O.le K.zero (HeatRatioK.Dk K Q k J) :=
  O.le_trans _ _ _ h1 (Dk_ge_one K O h1 Q hQ0 hQ1 k J hN)

theorem Dk_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat)
    (hN : 2 * k * (2 * k) + 4 * ((2 * k + 2) * (2 * k + 2)) + 1 ≤ (2 * (k + J) + 2) * (2 * (k + J) + 2)) :
    HeatRatioK.Dk K Q k J ≠ K.zero := fun e => by
  have h := Dk_ge_one K O h1 Q hQ0 hQ1 k J hN
  rw [e] at h
  exact h10 (O.le_antisymm _ _ h h1)

/-- **even → odd LR pair with the explicit D, all side conditions explicit** -/
theorem lr_even_odd_k (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k J r : Nat) (hpr : k + J ≤ r + 2)
    (hN : 2 * k * (2 * k) + 4 * ((2 * k + 2) * (2 * k + 2)) + 1 ≤ (2 * (k + J) + 2) * (2 * (k + J) + 2))
    (hρ : O.le (K.mul (two K) (K.mul (cN K 4) (pwR K Q (8 * (k + 1))))) K.one)
    (a b : R) (ha : O.le K.zero a)
    (hc : O.le (K.mul (K.mul (K.add (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (pwR K Q (4 * (k + J) + 5))) (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (K.mul (cN K 4) (pwR K (rho K Q (k + J)) (r + 1))))) (K.add (W0 K Q (k + J)) K.one)) a) (K.mul (HeatRatioK.Dk K Q k J) b)) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J) + 1)) (pwR K (K.mul Q Q) 2))) a) (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J))) (pwR K (K.mul Q Q) 2))) b) :=
  HeatLR1.lr_even_odd K O h1 h10 Q hQ hQ1 k J r hpr (HeatRatioK.Dk K Q k J) (Dk_nn K O h1 Q hQ hQ1 k J hN)
    (HeatRatioK.Dk_ok K O h1 Q hQ k J hρ) a b ha (Dk_ne K O h1 h10 Q hQ hQ1 k J hN) hc

end HeatDk

#print axioms HeatDk.W0_ge_one
#print axioms HeatDk.Dk_ge_one
#print axioms HeatDk.Dk_nn
#print axioms HeatDk.Dk_ne
#print axioms HeatDk.lr_even_odd_k
