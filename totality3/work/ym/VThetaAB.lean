/-
  ym/VThetaAB — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e3): the theta bound for every pair weight.
  The theta part of a pair is S_N(h) with h(d) = (A − B·d²)Q^{d²}, A = c₁, B = c₀ ≥ 0 (the three-term combination
  Θ_M − 2UΘ_{M+1} + UU₂Θ_{M+2} is linear in h). With W = [2N,N]_{Q²}, w_d = [2N,N+d]_{Q²}:
      Sm_lin       S_σ(a·f + b·g) = a·S_σ(f) + b·S_σ(g)
      pos_AB       S_N(w·h) = A·s_N M₀ − B·s_N M₂ ≥ 0                       (FullLink.SN_full at m = 1 and m = 0)
      theta_lo_AB  W·S_N(h) ≥ −2·Σ_{d<N} (W − w_{d+1})·(A + B(d+1)²)Q^{(d+1)²}
      theta_eps_AB S_N(h) ≥ −2·Q^{2N+1}·Σ_{d<N} (d+1)(A + B(d+1)²)
  Lean 4 core only, no axioms.
-/
import ym.VThetaSum

namespace VThetaAB

open YMChain LinkIntegral SU2Char HeatPair TripleMom TripleCoef QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem Sm_lin (a b : R) (f g : Nat → R) (σ : Nat) :
    AltSplit.Sm K (fun d => K.add (K.mul a (f d)) (K.mul b (g d))) σ
      = K.add (K.mul a (AltSplit.Sm K f σ)) (K.mul b (AltSplit.Sm K g σ)) := by
  show K.add (K.add (K.mul a (f 0)) (K.mul b (g 0))) (K.mul (K.add K.one K.one)
      (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.add (K.mul a (f (d + 1))) (K.mul b (g (d + 1))))) σ))
    = K.add (K.mul a (K.add (f 0) (K.mul (K.add K.one K.one) (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (f (d + 1))) σ))))
        (K.mul b (K.add (g 0) (K.mul (K.add K.one K.one) (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (g (d + 1))) σ))))
  rw [sumN_ext K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.add (K.mul a (f (d + 1))) (K.mul b (g (d + 1)))))
      (fun d => K.add (K.mul a (K.mul (AltSplit.sgn K (d + 1)) (f (d + 1)))) (K.mul b (K.mul (AltSplit.sgn K (d + 1)) (g (d + 1)))))
      (fun d => by
        show K.mul (AltSplit.sgn K (d + 1)) (K.add (K.mul a (f (d + 1))) (K.mul b (g (d + 1))))
          = K.add (K.mul a (K.mul (AltSplit.sgn K (d + 1)) (f (d + 1)))) (K.mul b (K.mul (AltSplit.sgn K (d + 1)) (g (d + 1))))
        generalize AltSplit.sgn K (d + 1) = s; generalize f (d + 1) = x; generalize g (d + 1) = y; lib_ring) σ,
    sumN_add, sumN_mul, sumN_mul]
  generalize sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (f (d + 1))) σ = S
  generalize sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (g (d + 1))) σ = T
  generalize f 0 = x; generalize g 0 = y
  lib_ring

/-- h(d) = (A − B·d²)·Q^{d²} -/
def hAB (Q A B : R) (d : Nat) : R := K.mul (K.add A (K.neg (K.mul B (K.mul (cN K d) (cN K d))))) (pwR K Q (d * d))

/-- H(d) = (A + B·d²)·Q^{d²} -/
def HAB (Q A B : R) (d : Nat) : R := K.mul (K.add A (K.mul B (K.mul (cN K d) (cN K d)))) (pwR K Q (d * d))

/-- (d+1)(A + B(d+1)²) -/
def cwAB (A B : R) (d : Nat) : R := K.mul (cN K (d + 1)) (K.add A (K.mul B (K.mul (cN K (d + 1)) (cN K (d + 1)))))

theorem pos_AB (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hQ0 : O.le K.zero Q) (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one)
    (N : Nat) (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) :
    O.le K.zero (AltSplit.Sm K (fun d => K.mul (VThetaLo.wN K Q N d) (hAB K Q A B d)) N) := by
  have pt : ∀ d, K.mul (VThetaLo.wN K Q N d) (hAB K Q A B d)
      = K.add (K.mul A (FullLink.fM K (prodC K (aQ K Q) N) N K.one d))
          (K.mul (K.add B (K.neg A)) (FullLink.fM K (prodC K (aQ K Q) N) N K.zero d)) := by
    intro d
    unfold FullLink.fM VThetaLo.wN hAB
    rw [TripleA.cext K O F h10 Q hQ N d]
    lib_ring
  rw [VThetaLo.Sm_ext K _ (fun d => K.add (K.mul A (FullLink.fM K (prodC K (aQ K Q) N) N K.one d))
      (K.mul (K.add B (K.neg A)) (FullLink.fM K (prodC K (aQ K Q) N) N K.zero d))) pt N,
    Sm_lin K A (K.add B (K.neg A)) (FullLink.fM K (prodC K (aQ K Q) N) N K.one) (FullLink.fM K (prodC K (aQ K Q) N) N K.zero) N,
    FullLink.SN_full K O F h1 h10 Q hQ hq0 hq1 hqne N K.one, FullLink.SN_full K O F h1 h10 Q hQ hq0 hq1 hqne N K.zero]
  have hs := TripleSign.sign_mom K O h1 (aQ K Q) (fun n => BDom.pwN K O h1 Q hQ0 (2 * n + 1)) N
  have a := O.mul_nonneg _ _ hA hs.1
  have b := O.mul_nonneg _ _ hB (O.le_trans _ _ _ (R2aAbs.leq K O K.zero _ (by lib_ring)) (BTail3.negLe K O _ _ hs.2))
  have c := O.add_le_add _ _ _ _ a b
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ c (R2aAbs.leq K O _ _ (by lib_ring)))

theorem h_abs_AB (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (A B : R) (hA : O.le K.zero A)
    (hB : O.le K.zero B) (d : Nat) :
    O.le (K.neg (HAB K Q A B d)) (hAB K Q A B d) ∧ O.le (hAB K Q A B d) (HAB K Q A B d) ∧ O.le K.zero (HAB K Q A B d) := by
  unfold hAB HAB
  have P := ThetaDup5.pw_nn K O Q hQ0 h1 (d * d)
  have bc := O.mul_nonneg _ _ hB (QuatUnit.sq_nn K O (cN K d))
  refine ⟨?_, ?_, O.mul_nonneg _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ hA bc)) P⟩
  · apply VThetaLo.le_of_sub_nn K O
    have := O.mul_nonneg _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ hA hA)) P
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (R2aAbs.leq K O _ _ (by lib_ring)))
  · apply VThetaLo.le_of_sub_nn K O
    have := O.mul_nonneg _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ bc bc)) P
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (R2aAbs.leq K O _ _ (by lib_ring)))

theorem theta_lo_AB (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hQ0 : O.le K.zero Q) (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one)
    (N : Nat) (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) :
    O.le (K.neg (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (K.add (VThetaLo.wN K Q N 0) (K.neg (VThetaLo.wN K Q N (d + 1)))) (HAB K Q A B (d + 1))) N)))
      (K.mul (VThetaLo.wN K Q N 0) (AltSplit.Sm K (hAB K Q A B) N)) := by
  have pos := pos_AB K O F h1 h10 Q hQ hQ0 hq0 hq1 hqne N A B hA hB
  have hwl : ∀ d, d < N → O.le K.zero (K.add (VThetaLo.wN K Q N 0) (K.neg (VThetaLo.wN K Q N (d + 1)))) := by
    intro d hd
    obtain ⟨u, e⟩ := VThetaLo.split_le (d + 1) N hd
    subst e
    unfold VThetaLo.wN
    exact (VThetaErr.wt_gap K O F h1 h10 (K.mul Q Q) hq0 hq1 hqne (d + 1) u).1
  have b : O.le (K.neg (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (K.add (VThetaLo.wN K Q N 0) (K.neg (VThetaLo.wN K Q N (d + 1)))) (HAB K Q A B (d + 1))) N)))
      (K.add (K.mul (VThetaLo.wN K Q N 0) (AltSplit.Sm K (hAB K Q A B) N))
        (K.neg (AltSplit.Sm K (fun d => K.mul (VThetaLo.wN K Q N d) (hAB K Q A B d)) N))) :=
    (VThetaErr.sm_bnd K O (VThetaLo.wN K Q N 0) (VThetaLo.wN K Q N) (hAB K Q A B)
      (fun d => K.add (VThetaLo.wN K Q N 0) (K.neg (VThetaLo.wN K Q N d))) (HAB K Q A B) rfl N hwl
      (fun d _ => O.le_refl _) (fun d _ => (h_abs_AB K O h1 Q hQ0 A B hA hB (d + 1)).1)
      (fun d _ => (h_abs_AB K O h1 Q hQ0 A B hA hB (d + 1)).2.1)
      (fun d _ => (h_abs_AB K O h1 Q hQ0 A B hA hB (d + 1)).2.2)).1
  have s := O.add_le_add _ _ _ _ b pos
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring)))

theorem cwAB_nn (h1 : O.le K.zero K.one) (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (d : Nat) :
    O.le K.zero (cwAB K A B d) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _)
    (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
      (O.add_le_add _ _ _ _ hA (O.mul_nonneg _ _ hB (QuatUnit.sq_nn K O _))))

theorem term_bd_AB (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one)
    (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (d u : Nat) :
    O.le (K.mul (K.add (VThetaLo.wN K Q (d + 1 + u) 0) (K.neg (VThetaLo.wN K Q (d + 1 + u) (d + 1))))
        (HAB K Q A B (d + 1)))
      (K.mul (K.mul (VThetaLo.wN K Q (d + 1 + u) 0) (cwAB K A B d)) (pwR K Q (2 * (d + 1 + u) + 1))) := by
  have df := (VThetaEps.defect K O F h1 h10 (K.mul Q Q) hq0 hq1 hqne (d + 1) u).2
  have Hn := (h_abs_AB K O h1 Q hQ0 A B hA hB (d + 1)).2.2
  have s1 := O.mul_le_mul_right _ _ _ df Hn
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
  have c0 := cwAB_nn K O h1 A B hA hB d
  have s3 := O.mul_le_mul_right _ _ (K.mul (QBinom.G K (K.mul Q Q) (2 * (d + 1 + u)) (d + 1 + u)) (cwAB K A B d)) s2
    (O.mul_nonneg _ _ W0 c0)
  unfold VThetaLo.wN HAB cwAB
  rw [show d + 1 + u + 0 = d + 1 + u from rfl]
  unfold HAB at s1
  unfold cwAB at s3
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
    (O.le_trans _ _ _ s3 (R2aAbs.leq K O _ _ (by lib_ring))))

/-- **plain theta window sum of a pair weight, explicit error** -/
theorem theta_eps_AB (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one)
    (hqne : K.mul Q Q ≠ K.one) (N : Nat) (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) :
    O.le (K.neg (K.mul (K.mul (K.add K.one K.one) (pwR K Q (2 * N + 1))) (sumN K (cwAB K A B) N)))
      (AltSplit.Sm K (hAB K Q A B) N) := by
  have lo := theta_lo_AB K O F h1 h10 Q hQ hQ0 hq0 hq1 hqne N A B hA hB
  have tb : O.le (sumN K (fun d => K.mul (K.add (VThetaLo.wN K Q N 0) (K.neg (VThetaLo.wN K Q N (d + 1))))
        (HAB K Q A B (d + 1))) N)
      (sumN K (fun d => K.mul (K.mul (VThetaLo.wN K Q N 0) (cwAB K A B d)) (pwR K Q (2 * N + 1))) N) := by
    apply VThetaSum.sum_le_lt K O
    intro d hd
    obtain ⟨u, e⟩ := VThetaLo.split_le (d + 1) N hd
    subst e
    exact term_bd_AB K O F h1 h10 Q hQ0 hQ1 hq0 hq1 hqne A B hA hB d u
  have fac : sumN K (fun d => K.mul (K.mul (VThetaLo.wN K Q N 0) (cwAB K A B d)) (pwR K Q (2 * N + 1))) N
      = K.mul (VThetaLo.wN K Q N 0) (K.mul (sumN K (cwAB K A B) N) (pwR K Q (2 * N + 1))) := by
    rw [← ThetaDup5.sumN_mulc K, ← sumN_mul]
    apply sumN_ext; intro d; (try dsimp only); lib_ring
  rw [fac] at tb
  have two := O.add_le_add _ _ _ _ tb tb
  have nb := VThetaErr.neg_le K O _ _ two
  have c1 : O.le (K.neg (K.mul (K.add K.one K.one) (K.mul (VThetaLo.wN K Q N 0)
      (K.mul (sumN K (cwAB K A B) N) (pwR K Q (2 * N + 1)))))) (K.mul (VThetaLo.wN K Q N 0) (AltSplit.Sm K (hAB K Q A B) N)) :=
    O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ nb
      (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) lo))
  have W1 : O.le K.one (VThetaLo.wN K Q N 0) := by
    unfold VThetaLo.wN
    rw [show 2 * N = N + N by lib_nat, show N + 0 = N from rfl]
    exact QBinomBd.G_ge_one K O h1 (K.mul Q Q) hq0 N N
  have W0 : O.le K.zero (VThetaLo.wN K Q N 0) := O.le_trans _ _ _ h1 W1
  have Wne : VThetaLo.wN K Q N 0 ≠ K.zero := by
    intro e; rw [e] at W1; exact h10 (O.le_antisymm _ _ W1 h1)
  apply O.pos_cancel _ _ _ W0 Wne
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ c1 (R2aAbs.leq K O _ _ (by lib_ring)))

end VThetaAB

#print axioms VThetaAB.Sm_lin
#print axioms VThetaAB.pos_AB
#print axioms VThetaAB.h_abs_AB
#print axioms VThetaAB.theta_lo_AB
#print axioms VThetaAB.cwAB_nn
#print axioms VThetaAB.term_bd_AB
#print axioms VThetaAB.theta_eps_AB
