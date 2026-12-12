/-
  ym/VThetaSum — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e3): the plain theta window sum with an explicit error.
  For 0 ≤ Q ≤ 1, Q² < 1, h_m(d) = (m² − d²)Q^{d²} (VThetaLo.hm):
      term_bd     (W − w_{d+1})·H_m(d+1) ≤ W·[(d+1)(m² + (d+1)²)]·Q^{2N+1}      (d < N)
      theta_eps   S_N(h_m) ≥ −2·Q^{2N+1}·Σ_{d<N} (d+1)(m² + (d+1)²)
  (the exponent: 2(N − d) + (d+1)² = 2N + 1 + d²; W = [2N,N]_{Q²} ≥ 1 is cancelled).
  Lean 4 core only, no axioms.
-/
import ym.VThetaLo
import ym.VThetaEps

namespace VThetaSum

open YMChain LinkIntegral SU2Char HeatPair TripleMom TripleCoef QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_le_lt (f g : Nat → R) : ∀ n, (∀ i, i < n → O.le (f i) (g i)) → O.le (sumN K f n) (sumN K g n)
  | 0, _ => O.le_refl _
  | n + 1, h => O.add_le_add _ _ _ _ (sum_le_lt f g n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

/-- c_d(m) = (d+1)(m² + (d+1)²) -/
def cw (m : R) (d : Nat) : R := K.mul (cN K (d + 1)) (K.add (K.mul m m) (K.mul (cN K (d + 1)) (cN K (d + 1))))

theorem cw_nn (h1 : O.le K.zero K.one) (m : R) (d : Nat) : O.le K.zero (cw K m d) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _)
    (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ (QuatUnit.sq_nn K O m) (QuatUnit.sq_nn K O _)))

theorem term_bd (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one)
    (m : R) (d u : Nat) :
    O.le (K.mul (K.add (VThetaLo.wN K Q (d + 1 + u) 0) (K.neg (VThetaLo.wN K Q (d + 1 + u) (d + 1))))
        (VThetaLo.Hm K Q m (d + 1)))
      (K.mul (K.mul (VThetaLo.wN K Q (d + 1 + u) 0) (cw K m d)) (pwR K Q (2 * (d + 1 + u) + 1))) := by
  have df := (VThetaEps.defect K O F h1 h10 (K.mul Q Q) hq0 hq1 hqne (d + 1) u).2
  have Hn := (VThetaLo.h_abs K O h1 Q hQ0 m (d + 1)).2.2
  have s1 := O.mul_le_mul_right _ _ _ df Hn
  -- Q^{2(u+1)}·Q^{(d+1)²} = Q^{2N+1}·Q^{d²} ≤ Q^{2N+1}
  have pe : K.mul (pwR K (K.mul Q Q) (u + 1)) (pwR K Q ((d + 1) * (d + 1)))
      = K.mul (pwR K Q (2 * (d + 1 + u) + 1)) (pwR K Q (d * d)) := by
    rw [TripleCoef.pw2, ← GKS.pwR_add, ← GKS.pwR_add,
      show u + 1 + (u + 1) + (d + 1) * (d + 1) = 2 * (d + 1 + u) + 1 + d * d by lib_nat]
  have pd := Tail.pw_le_one K O h1 Q hQ0 hQ1 (d * d)
  have pN := ThetaDup5.pw_nn K O Q hQ0 h1 (2 * (d + 1 + u) + 1)
  have s2 : O.le (K.mul (pwR K (K.mul Q Q) (u + 1)) (pwR K Q ((d + 1) * (d + 1)))) (pwR K Q (2 * (d + 1 + u) + 1)) := by
    rw [pe]
    have := O.mul_le_mul_right _ _ _ pd pN
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (R2aAbs.leq K O _ _ (by lib_ring)))
  have W0 := QBinomBd.G_nn K O h1 (K.mul Q Q) hq0 (2 * (d + 1 + u)) (d + 1 + u)
  have c0 := cw_nn K O h1 m d
  have s3 := O.mul_le_mul_right _ _ (K.mul (QBinom.G K (K.mul Q Q) (2 * (d + 1 + u)) (d + 1 + u)) (cw K m d)) s2
    (O.mul_nonneg _ _ W0 c0)
  unfold VThetaLo.wN VThetaLo.Hm cw
  rw [show d + 1 + u + 0 = d + 1 + u from rfl]
  unfold VThetaLo.Hm at s1
  unfold cw at s3
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
    (O.le_trans _ _ _ s3 (R2aAbs.leq K O _ _ (by lib_ring))))

/-- **plain theta window sum, explicit error** -/
theorem theta_eps (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one)
    (hqne : K.mul Q Q ≠ K.one) (N : Nat) (m : R) :
    O.le (K.neg (K.mul (K.mul (K.add K.one K.one) (pwR K Q (2 * N + 1))) (sumN K (cw K m) N)))
      (AltSplit.Sm K (VThetaLo.hm K Q m) N) := by
  have lo := VThetaLo.theta_lo K O F h1 h10 Q hQ hQ0 hq0 hq1 hqne N m
  have tb : O.le (sumN K (fun d => K.mul (K.add (VThetaLo.wN K Q N 0) (K.neg (VThetaLo.wN K Q N (d + 1))))
        (VThetaLo.Hm K Q m (d + 1))) N)
      (sumN K (fun d => K.mul (K.mul (VThetaLo.wN K Q N 0) (cw K m d)) (pwR K Q (2 * N + 1))) N) := by
    apply sum_le_lt K O
    intro d hd
    obtain ⟨u, e⟩ := VThetaLo.split_le (d + 1) N hd
    subst e
    exact term_bd K O F h1 h10 Q hQ0 hQ1 hq0 hq1 hqne m d u
  have fac : sumN K (fun d => K.mul (K.mul (VThetaLo.wN K Q N 0) (cw K m d)) (pwR K Q (2 * N + 1))) N
      = K.mul (VThetaLo.wN K Q N 0) (K.mul (sumN K (cw K m) N) (pwR K Q (2 * N + 1))) := by
    rw [← ThetaDup5.sumN_mulc K, ← sumN_mul]
    apply sumN_ext; intro d; (try dsimp only); lib_ring
  rw [fac] at tb
  -- W·S ≥ −2·Σ T ≥ −2·W·Σc·Q^{2N+1}
  have two := O.add_le_add _ _ _ _ tb tb
  have nb := VThetaErr.neg_le K O _ _ two
  have c1 : O.le (K.neg (K.mul (K.add K.one K.one) (K.mul (VThetaLo.wN K Q N 0)
      (K.mul (sumN K (cw K m) N) (pwR K Q (2 * N + 1)))))) (K.mul (VThetaLo.wN K Q N 0) (AltSplit.Sm K (VThetaLo.hm K Q m) N)) :=
    O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ nb
      (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) lo))
  -- cancel W ≥ 1
  have W1 : O.le K.one (VThetaLo.wN K Q N 0) := by
    unfold VThetaLo.wN
    rw [show 2 * N = N + N by lib_nat, show N + 0 = N from rfl]
    exact QBinomBd.G_ge_one K O h1 (K.mul Q Q) hq0 N N
  have W0 : O.le K.zero (VThetaLo.wN K Q N 0) := O.le_trans _ _ _ h1 W1
  have Wne : VThetaLo.wN K Q N 0 ≠ K.zero := by
    intro e; rw [e] at W1; exact h10 (O.le_antisymm _ _ W1 h1)
  apply O.pos_cancel _ _ _ W0 Wne
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ c1 (R2aAbs.leq K O _ _ (by lib_ring)))

end VThetaSum

#print axioms VThetaSum.sum_le_lt
#print axioms VThetaSum.cw_nn
#print axioms VThetaSum.term_bd
#print axioms VThetaSum.theta_eps
