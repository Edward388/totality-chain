/-
  ym/HeatAx — T45, G78m route (f), part 6e(r): consecutive outer moments shrink geometrically (0 ≤ Q ≤ 1):
    f(t+1) ≤ ρ f(t),  f(t) = M_t² Q^{M_t²},  M_t = 2p+2+2t,  ρ = 4 Q^{8p+12},
  hence f(t+j) ≤ ρ^j f(t) and the far moments of HeatXtr satisfy
    Ax_p(r) ≤ ρ^{r+1} · A_p(p).
  Lean 4 core only, no axioms.
-/
import ym.HeatXo

namespace HeatAx

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 MigdalCone HeatXtr

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def fA (Q : R) (p t : Nat) : R := K.mul (cN K (Mt p t * Mt p t)) (pwR K Q (Mt p t * Mt p t))

def rho (Q : R) (p : Nat) : R := K.mul (cN K 4) (pwR K Q (8 * p + 12))

theorem sq_key (p t : Nat) : Mt p (t + 1) * Mt p (t + 1) ≤ 4 * (Mt p t * Mt p t) := by
  show (2 * p + 2 + 2 * (t + 1)) * (2 * p + 2 + 2 * (t + 1)) ≤ 4 * ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t))
  have h : 2 * p + 2 + 2 * (t + 1) ≤ 2 * (2 * p + 2 + 2 * t) := by
    rw [show 2 * (2 * p + 2 + 2 * t) = (2 * p + 2 + 2 * (t + 1)) + (2 * p + 2 * t) by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := Nat.mul_le_mul h h
  rw [show 2 * (2 * p + 2 + 2 * t) * (2 * (2 * p + 2 + 2 * t)) = 4 * ((2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t)) by lib_nat] at h2
  exact h2

theorem exp_key (p t : Nat) : 8 * p + 12 + Mt p t * Mt p t ≤ Mt p (t + 1) * Mt p (t + 1) := by
  show 8 * p + 12 + (2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t) ≤ (2 * p + 2 + 2 * (t + 1)) * (2 * p + 2 + 2 * (t + 1))
  rw [show (2 * p + 2 + 2 * (t + 1)) * (2 * p + 2 + 2 * (t + 1))
    = 8 * p + 12 + (2 * p + 2 + 2 * t) * (2 * p + 2 + 2 * t) + 8 * t by lib_nat]
  exact Nat.le_add_right _ _

theorem fA_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p t : Nat) : O.le K.zero (fA K Q p t) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _)

theorem rho_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p : Nat) : O.le K.zero (rho K Q p) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (AreaLower.pw_nn K O Q hQ h1 _)

/-- **one step** -/
theorem fA_step (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p t : Nat) :
    O.le (fA K Q p (t + 1)) (K.mul (rho K Q p) (fA K Q p t)) := by
  show O.le (K.mul (cN K (Mt p (t + 1) * Mt p (t + 1))) (pwR K Q (Mt p (t + 1) * Mt p (t + 1))))
    (K.mul (K.mul (cN K 4) (pwR K Q (8 * p + 12))) (K.mul (cN K (Mt p t * Mt p t)) (pwR K Q (Mt p t * Mt p t))))
  have hc := SU2CharExp.cN_mono K O h1 _ _ (sq_key p t)
  rw [SU2CharExp.cN_mul K 4] at hc
  have hq := ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (exp_key p t)
  rw [GKS.pwR_add K Q (8 * p + 12)] at hq
  have s1 := O.mul_le_mul_right _ _ _ hc (AreaLower.pw_nn K O Q hQ0 h1 (Mt p (t + 1) * Mt p (t + 1)))
  have s2 := O.mul_le_mul_right _ _ _ hq (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (SU2CharExp.cN_nn K O h1 (Mt p t * Mt p t)))
  generalize cN K (Mt p (t + 1) * Mt p (t + 1)) = b at s1 ⊢
  generalize pwR K Q (Mt p (t + 1) * Mt p (t + 1)) = x at s1 s2 ⊢
  generalize cN K 4 = f at s1 s2 ⊢
  generalize cN K (Mt p t * Mt p t) = c at s1 s2 ⊢
  generalize pwR K Q (8 * p + 12) = y at s2 ⊢
  generalize pwR K Q (Mt p t * Mt p t) = z at s2 ⊢
  rw [show K.mul (K.mul f c) x = K.mul x (K.mul f c) by lib_ring] at s1
  rw [show K.mul (K.mul f y) (K.mul c z) = K.mul (K.mul y z) (K.mul f c) by lib_ring]
  exact O.le_trans _ _ _ s1 s2

/-- **j steps** -/
theorem fA_iter (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p t : Nat) :
    ∀ j, O.le (fA K Q p (t + j)) (K.mul (pwR K (rho K Q p) j) (fA K Q p t))
  | 0 => by
    show O.le (fA K Q p t) (K.mul K.one (fA K Q p t))
    rw [show K.mul K.one (fA K Q p t) = fA K Q p t by lib_ring]
    exact O.le_refl _
  | j + 1 => by
    have ih := fA_iter h1 Q hQ0 hQ1 p t j
    have st := fA_step K O h1 Q hQ0 hQ1 p (t + j)
    have s := O.mul_le_mul_right _ _ _ ih (rho_nn K O h1 Q hQ0 p)
    rw [show t + (j + 1) = t + j + 1 by lib_nat, GKS.pwR_add K (rho K Q p) j 1]
    generalize fA K Q p (t + j) = a at st s
    generalize fA K Q p t = b at s ⊢
    generalize pwR K (rho K Q p) j = w at s ⊢
    have e1 : pwR K (rho K Q p) 1 = K.mul K.one (rho K Q p) := rfl
    rw [e1]
    generalize rho K Q p = ρ at st s ⊢
    rw [show K.mul a ρ = K.mul ρ a by lib_ring,
      show K.mul (K.mul w b) ρ = K.mul (K.mul w (K.mul K.one ρ)) b by lib_ring] at s
    exact O.le_trans _ _ _ st s

/-- **far outer moments ≤ ρ^{r+1} × near ones** -/
theorem Ax_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p r : Nat) :
    O.le (Ax K Q p r) (K.mul (pwR K (rho K Q p) (r + 1)) (Aout K Q p p)) := by
  show O.le (QBinom.sumN K _ p) (K.mul _ (QBinom.sumN K _ p))
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ p (fun t _ => by
    have h := fA_iter K O h1 Q hQ0 hQ1 p t (r + 1)
    rw [show t + (r + 1) = r + 1 + t by lib_nat] at h
    exact h)

end HeatAx

#print axioms HeatAx.sq_key
#print axioms HeatAx.exp_key
#print axioms HeatAx.fA_nn
#print axioms HeatAx.rho_nn
#print axioms HeatAx.fA_step
#print axioms HeatAx.fA_iter
#print axioms HeatAx.Ax_le
