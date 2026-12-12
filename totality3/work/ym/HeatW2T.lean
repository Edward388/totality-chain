/-
  ym/HeatW2T — T45, G78m route (f), part 6e(f): the tail sum of HeatW2 is geometric (0 ≤ Q ≤ 1):
    Tl(k, J) ≤ (2k+2)² + 4 Q^{8(k+1)} · Tl(k, J),   Tl(k, J) = Σ_{j<J} (2(k+1+j))² Q^{8(k+1)j}.
  General step: a_{j+1} ≤ ρ a_j, a ≥ 0, ρ ≥ 0  ⇒  Σ_{j<J} a_j ≤ a_0 + ρ Σ_{j<J} a_j  (no division).
  Lean 4 core only, no axioms.
-/
import ym.HeatW2

namespace HeatW2T

open YMChain LinkIntegral SU2Char MigdalCone HeatFac2 HeatW2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **ratio-bounded sums** -/
theorem geo_sum (h1 : O.le K.zero K.one) (a : Nat → R) (ρ : R) (ha : ∀ j, O.le K.zero (a j)) (hρ : O.le K.zero ρ)
    (hstep : ∀ j, O.le (a (j + 1)) (K.mul ρ (a j))) :
    ∀ J, O.le (QBinom.sumN K a J) (K.add (a 0) (K.mul ρ (QBinom.sumN K a J)))
  | 0 => by
    show O.le K.zero (K.add (a 0) (K.mul ρ K.zero))
    have h := O.add_le_add _ _ _ _ (ha 0) (O.mul_nonneg _ _ hρ (O.le_refl K.zero))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h
    exact h
  | J + 1 => by
    rw [ThetaDup2.sumN_front]
    have hs : O.le (QBinom.sumN K (fun i => a (i + 1)) J) (QBinom.sumN K (fun i => K.mul ρ (a i)) J) :=
      TripleE.sumN_mono_lt K O _ _ J (fun i _ => hstep i)
    rw [QBinom.sumN_mul] at hs
    have hJ : O.le (QBinom.sumN K a J) (QBinom.sumN K a (J + 1)) := by
      show O.le (QBinom.sumN K a J) (K.add (QBinom.sumN K a J) (a J))
      have h := O.add_le_add _ _ _ _ (O.le_refl (QBinom.sumN K a J)) (ha J)
      rw [DetChain.add_zero'] at h
      exact h
    have hm := O.mul_le_mul_right _ _ _ hJ hρ
    rw [ThetaDup2.sumN_front] at hm
    have hc : O.le (K.mul ρ (QBinom.sumN K a J)) (K.mul (QBinom.sumN K a J) ρ) := by
      rw [K.mul_comm]; exact O.le_refl _
    exact O.add_le_add _ _ _ _ (O.le_refl _) (O.le_trans _ _ _ hs (O.le_trans _ _ _ hc (by
      rw [K.mul_comm (K.add (a 0) (QBinom.sumN K (fun i => a (i + 1)) J)) ρ] at hm
      exact hm)))

theorem sq_step (k j : Nat) :
    2 * (k + 1 + (j + 1)) * (2 * (k + 1 + (j + 1))) ≤ 4 * (2 * (k + 1 + j) * (2 * (k + 1 + j))) := by
  have h : 2 * (k + 1 + (j + 1)) ≤ 2 * (2 * (k + 1 + j)) := by
    rw [show 2 * (2 * (k + 1 + j)) = 2 * (k + 1 + (j + 1)) + 2 * (k + j) by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := Nat.mul_le_mul h h
  rw [show 2 * (2 * (k + 1 + j)) * (2 * (2 * (k + 1 + j))) = 4 * (2 * (k + 1 + j) * (2 * (k + 1 + j))) by lib_nat] at h2
  exact h2

/-- **the tail sum of HeatW2 is geometric with ratio 4 Q^{8(k+1)}** -/
theorem Tl_geo (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k J : Nat) :
    O.le (Tl K Q k J)
      (K.add (cN K (2 * (k + 1) * (2 * (k + 1))))
        (K.mul (K.mul (cN K 4) (pwR K Q (8 * (k + 1)))) (Tl K Q k J))) := by
  have hg := geo_sum K O h1 (fun j => K.mul (cN K (2 * (k + 1 + j) * (2 * (k + 1 + j)))) (pwR K Q (8 * (k + 1) * j)))
    (K.mul (cN K 4) (pwR K Q (8 * (k + 1))))
    (fun j => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (AreaLower.pw_nn K O Q hQ0 h1 _))
    (fun j => by
      show O.le (K.mul (cN K (2 * (k + 1 + (j + 1)) * (2 * (k + 1 + (j + 1))))) (pwR K Q (8 * (k + 1) * (j + 1))))
        (K.mul (K.mul (cN K 4) (pwR K Q (8 * (k + 1))))
          (K.mul (cN K (2 * (k + 1 + j) * (2 * (k + 1 + j)))) (pwR K Q (8 * (k + 1) * j))))
      have hc := SU2CharExp.cN_mono K O h1 _ _ (sq_step k j)
      rw [SU2CharExp.cN_mul K 4] at hc
      have s := O.mul_le_mul_right _ _ _ hc (AreaLower.pw_nn K O Q hQ0 h1 (8 * (k + 1) * (j + 1)))
      rw [show 8 * (k + 1) * (j + 1) = 8 * (k + 1) + 8 * (k + 1) * j by lib_nat, GKS.pwR_add K Q (8 * (k + 1))] at s ⊢
      generalize cN K (2 * (k + 1 + (j + 1)) * (2 * (k + 1 + (j + 1)))) = b at s ⊢
      generalize cN K (2 * (k + 1 + j) * (2 * (k + 1 + j))) = c at s ⊢
      generalize cN K 4 = f at s ⊢
      generalize pwR K Q (8 * (k + 1)) = y at s ⊢
      generalize pwR K Q (8 * (k + 1) * j) = z at s ⊢
      rw [show K.mul (K.mul f c) (K.mul y z) = K.mul (K.mul f y) (K.mul c z) by lib_ring] at s
      exact s) J
  rw [show 2 * (k + 1 + 0) = 2 * (k + 1) by lib_nat, show 8 * (k + 1) * 0 = 0 by lib_nat] at hg
  have e : K.mul (cN K (2 * (k + 1) * (2 * (k + 1)))) (pwR K Q 0) = cN K (2 * (k + 1) * (2 * (k + 1))) := by
    show K.mul _ K.one = _
    lib_ring
  rw [e] at hg
  exact hg

end HeatW2T

#print axioms HeatW2T.geo_sum
#print axioms HeatW2T.sq_step
#print axioms HeatW2T.Tl_geo
