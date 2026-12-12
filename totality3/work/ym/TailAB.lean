/-
  ym/TailAB — T45, G78m route (f), part 6e(d): the odd outer tail against the even one (0 ≤ Q ≤ 1):
    (2p+2)² · A′_p(T) ≤ (2p+3)² · Q^{4p+5} · A_p(T),
  A_p = Σ_{t<T} M_t² Q^{M_t²} (M_t = 2p+2+2t),  A′_p = Σ_{t<T} (M_t+1)² Q^{(M_t+1)²}.
  Termwise: M₀(M+1) ≤ (M₀+1)M for M ≥ M₀, and (M+1)² ≥ M² + 2M₀ + 1.  Lean 4 core only, no axioms.
-/
import ym.HeatWinTheta

namespace TailAB

open YMChain LinkIntegral SU2Char MigdalCone HeatFac2 HeatOddB

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nat_key (p t : Nat) :
    (2 * p + 2) * (2 * p + 2) * ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t))
      ≤ (2 * p + 3) * (2 * p + 3) * ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t)) := by
  have h : (2 * p + 2) * (2 * p + 3 + 2 * t) ≤ (2 * p + 3) * (2 * p + 2 + 2 * t) := by
    rw [show (2 * p + 3) * (2 * p + 2 + 2 * t) = (2 * p + 2) * (2 * p + 3 + 2 * t) + 2 * t by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := Nat.mul_le_mul h h
  rw [show (2 * p + 2) * (2 * p + 3 + 2 * t) * ((2 * p + 2) * (2 * p + 3 + 2 * t))
      = (2 * p + 2) * (2 * p + 2) * ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)) by lib_nat,
    show (2 * p + 3) * (2 * p + 2 + 2 * t) * ((2 * p + 3) * (2 * p + 2 + 2 * t))
      = (2 * p + 3) * (2 * p + 3) * ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t)) by lib_nat] at h2
  exact h2

theorem exp_key (p t : Nat) :
    4 * p + 5 + (2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t) ≤ (2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t) := by
  rw [show (2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)
    = 4 * p + 5 + (2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t) + 4 * t by lib_nat]
  exact Nat.le_add_right _ _

theorem Ao_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p T : Nat) :
    O.le (K.mul (cN K ((2 * p + 2) * (2 * p + 2))) (Ao K Q p T))
      (K.mul (cN K ((2 * p + 3) * (2 * p + 3))) (K.mul (pwR K Q (4 * p + 5)) (Aout K Q p T))) := by
  show O.le (K.mul _ (QBinom.sumN K _ T)) (K.mul _ (K.mul _ (QBinom.sumN K _ T)))
  rw [← QBinom.sumN_mul, ← QBinom.sumN_mul, ← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ T (fun t _ => by
    show O.le (K.mul (cN K ((2 * p + 2) * (2 * p + 2))) (K.mul (cN K ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)))
        (pwR K Q ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)))))
      (K.mul (cN K ((2 * p + 3) * (2 * p + 3))) (K.mul (pwR K Q (4 * p + 5))
        (K.mul (cN K ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t))) (pwR K Q ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t))))))
    have hc := SU2CharExp.cN_mono K O h1 _ _ (nat_key p t)
    have hq := ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (exp_key p t)
    rw [GKS.pwR_add K Q (4 * p + 5)] at hq
    rw [SU2CharExp.cN_mul K ((2 * p + 2) * (2 * p + 2)) ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)),
      SU2CharExp.cN_mul K ((2 * p + 3) * (2 * p + 3)) ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t))] at hc
    have hx0 := AreaLower.pw_nn K O Q hQ0 h1 ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t))
    have hc0 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 ((2 * p + 3) * (2 * p + 3)))
      (SU2CharExp.cN_nn K O h1 ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t)))
    have s1 := O.mul_le_mul_right _ _ _ hc hx0
    have s2 := O.mul_le_mul_right _ _ _ hq hc0
    generalize cN K ((2 * p + 2) * (2 * p + 2)) = a at s1 s2 ⊢
    generalize cN K ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)) = b at s1 s2 ⊢
    generalize cN K ((2 * p + 3) * (2 * p + 3)) = c at s1 s2 ⊢
    generalize cN K ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t)) = d at s1 s2 ⊢
    generalize pwR K Q ((2 * p + 3 + 2 * t) * (2 * p + 3 + 2 * t)) = x at s1 s2 ⊢
    generalize pwR K Q (4 * p + 5) = y at s1 s2 ⊢
    generalize pwR K Q ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t)) = z at s1 s2 ⊢
    have e1 : K.mul a (K.mul b x) = K.mul (K.mul a b) x := by lib_ring
    have e2 : K.mul c (K.mul y (K.mul d z)) = K.mul (K.mul y z) (K.mul c d) := by lib_ring
    rw [e1, e2]
    exact O.le_trans _ _ _ s1 (by
      have e3 : K.mul (K.mul c d) x = K.mul x (K.mul c d) := K.mul_comm _ _
      rw [e3]; exact s2))

end TailAB

#print axioms TailAB.nat_key
#print axioms TailAB.exp_key
#print axioms TailAB.Ao_le
