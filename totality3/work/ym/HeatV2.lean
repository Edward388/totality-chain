/-
  ym/HeatV2 — T45, G78m route (f), part 6e(n): the odd-window second moment split at a cut k (0 ≤ Q ≤ 1):
    V₂(k+J) ≤ (2k+1)² · V₀(k+J) + 2 · Q^{(2k+3)²} · To(k, J),
    To(k, J) = Σ_{j<J} (2(k+1+j)+1)² · Q^{4(2k+3)j}  ≤  (2k+3)² + 4 Q^{4(2k+3)} · To(k, J),
  and To ≤ 2(2k+3)² once 2·4·Q^{4(2k+3)} ≤ 1.  Odd counterpart of HeatW2 / HeatW2T / HeatRatioK.Tl_two.
  Lean 4 core only, no axioms.
-/
import ym.HeatRatioK

namespace HeatV2

open YMChain LinkIntegral SU2Char MigdalCone HeatFac2 HeatOddB HeatW2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def To (Q : R) (k J : Nat) : R :=
  QBinom.sumN K (fun j => K.mul (cN K ((2 * (k + 1 + j) + 1) * (2 * (k + 1 + j) + 1))) (pwR K Q (4 * (2 * k + 3) * j))) J

theorem sq_le (c k : Nat) (h : c < k + 1) : (2 * c + 1) * (2 * c + 1) ≤ (2 * k + 1) * (2 * k + 1) := by
  have h2 : 2 * c + 1 ≤ 2 * k + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h))
  exact Nat.mul_le_mul h2 h2

theorem exp_tail (k j : Nat) :
    (2 * k + 3) * (2 * k + 3) + 4 * (2 * k + 3) * j ≤ (2 * (k + 1 + j) + 1) * (2 * (k + 1 + j) + 1) := by
  rw [show (2 * (k + 1 + j) + 1) * (2 * (k + 1 + j) + 1) = (2 * k + 3) * (2 * k + 3) + 4 * (2 * k + 3) * j + 4 * (j * j) by
    lib_nat]
  exact Nat.le_add_right _ _

theorem head_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k : Nat) :
    O.le (QBinom.sumN K (fun c => K.mul (mu K (2 * c + 1))
        (K.mul (cN K ((2 * c + 1) * (2 * c + 1))) (pwR K Q ((2 * c + 1) * (2 * c + 1))))) (k + 1))
      (K.mul (cN K ((2 * k + 1) * (2 * k + 1)))
        (QBinom.sumN K (fun c => K.mul (mu K (2 * c + 1)) (pwR K Q ((2 * c + 1) * (2 * c + 1)))) (k + 1))) := by
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ (k + 1) (fun c hc => by
    have hc' := SU2CharExp.cN_mono K O h1 _ _ (sq_le c k hc)
    have hx := O.mul_nonneg _ _ (mu_nn K O h1 (2 * c + 1)) (AreaLower.pw_nn K O Q hQ0 h1 ((2 * c + 1) * (2 * c + 1)))
    have s := O.mul_le_mul_right _ _ _ hc' hx
    generalize cN K ((2 * c + 1) * (2 * c + 1)) = a at s ⊢
    generalize cN K ((2 * k + 1) * (2 * k + 1)) = b at s ⊢
    generalize mu K (2 * c + 1) = m at s ⊢
    generalize pwR K Q ((2 * c + 1) * (2 * c + 1)) = x at s ⊢
    rw [show K.mul m (K.mul a x) = K.mul a (K.mul m x) by lib_ring]
    exact s)

theorem tail_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat) :
    O.le (QBinom.sumN K (fun i => K.mul (mu K (2 * (k + 1 + i) + 1))
        (K.mul (cN K ((2 * (k + 1 + i) + 1) * (2 * (k + 1 + i) + 1))) (pwR K Q ((2 * (k + 1 + i) + 1) * (2 * (k + 1 + i) + 1))))) J)
      (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (To K Q k J))) := by
  show O.le _ (K.mul _ (K.mul _ (QBinom.sumN K _ J)))
  rw [← QBinom.sumN_mul, ← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ J (fun i _ => by
    show O.le (K.mul (mu K (2 * (k + 1 + i) + 1))
        (K.mul (cN K ((2 * (k + 1 + i) + 1) * (2 * (k + 1 + i) + 1))) (pwR K Q ((2 * (k + 1 + i) + 1) * (2 * (k + 1 + i) + 1)))))
      (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3)))
        (K.mul (cN K ((2 * (k + 1 + i) + 1) * (2 * (k + 1 + i) + 1))) (pwR K Q (4 * (2 * k + 3) * i)))))
    have hmu : mu K (2 * (k + 1 + i) + 1) = two K := rfl
    rw [hmu]
    have hq := ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (exp_tail k i)
    rw [GKS.pwR_add K Q ((2 * k + 3) * (2 * k + 3))] at hq
    have hc := O.mul_nonneg _ _ (two_nn K O h1) (SU2CharExp.cN_nn K O h1 ((2 * (k + 1 + i) + 1) * (2 * (k + 1 + i) + 1)))
    have s := O.mul_le_mul_right _ _ _ hq hc
    generalize two K = t at s ⊢
    generalize cN K ((2 * (k + 1 + i) + 1) * (2 * (k + 1 + i) + 1)) = a at s ⊢
    generalize pwR K Q ((2 * (k + 1 + i) + 1) * (2 * (k + 1 + i) + 1)) = x at s ⊢
    generalize pwR K Q ((2 * k + 3) * (2 * k + 3)) = y at s ⊢
    generalize pwR K Q (4 * (2 * k + 3) * i) = z at s ⊢
    rw [show K.mul t (K.mul a x) = K.mul x (K.mul t a) by lib_ring,
      show K.mul t (K.mul y (K.mul a z)) = K.mul (K.mul y z) (K.mul t a) by lib_ring]
    exact s)

/-- **odd second window moment, split at k** -/
theorem V2_split (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat) :
    O.le (V2 K Q (k + J))
      (K.add (K.mul (cN K ((2 * k + 1) * (2 * k + 1))) (V0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3))) (To K Q k J)))) := by
  show O.le (QBinom.sumN K _ (k + J + 1)) (K.add (K.mul _ (QBinom.sumN K _ (k + J + 1))) _)
  rw [show k + J + 1 = (k + 1) + J by lib_nat, ThetaDup4.sumN_split K _ (k + 1) J, ThetaDup4.sumN_split K _ (k + 1) J]
  exact fin_step K O _ _ _ _ _ (O.add_le_add _ _ _ _ (head_le K O h1 Q hQ0 k) (tail_le K O h1 Q hQ0 hQ1 k J))
    (TripleE.sumN_nn K O _ (fun i => O.mul_nonneg _ _ (mu_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)) J)
    (SU2CharExp.cN_nn K O h1 _)

theorem sq_step (k j : Nat) :
    (2 * (k + 1 + (j + 1)) + 1) * (2 * (k + 1 + (j + 1)) + 1) ≤ 4 * ((2 * (k + 1 + j) + 1) * (2 * (k + 1 + j) + 1)) := by
  have h : 2 * (k + 1 + (j + 1)) + 1 ≤ 2 * (2 * (k + 1 + j) + 1) := by
    rw [show 2 * (2 * (k + 1 + j) + 1) = (2 * (k + 1 + (j + 1)) + 1) + (2 * k + 2 * j + 1) by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := Nat.mul_le_mul h h
  rw [show 2 * (2 * (k + 1 + j) + 1) * (2 * (2 * (k + 1 + j) + 1))
    = 4 * ((2 * (k + 1 + j) + 1) * (2 * (k + 1 + j) + 1)) by lib_nat] at h2
  exact h2

theorem To_geo (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k J : Nat) :
    O.le (To K Q k J)
      (K.add (cN K ((2 * k + 3) * (2 * k + 3)))
        (K.mul (K.mul (cN K 4) (pwR K Q (4 * (2 * k + 3)))) (To K Q k J))) := by
  have hg := HeatW2T.geo_sum K O h1
    (fun j => K.mul (cN K ((2 * (k + 1 + j) + 1) * (2 * (k + 1 + j) + 1))) (pwR K Q (4 * (2 * k + 3) * j)))
    (K.mul (cN K 4) (pwR K Q (4 * (2 * k + 3))))
    (fun j => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (AreaLower.pw_nn K O Q hQ0 h1 _))
    (fun j => by
      show O.le (K.mul (cN K ((2 * (k + 1 + (j + 1)) + 1) * (2 * (k + 1 + (j + 1)) + 1))) (pwR K Q (4 * (2 * k + 3) * (j + 1))))
        (K.mul (K.mul (cN K 4) (pwR K Q (4 * (2 * k + 3))))
          (K.mul (cN K ((2 * (k + 1 + j) + 1) * (2 * (k + 1 + j) + 1))) (pwR K Q (4 * (2 * k + 3) * j))))
      have hc := SU2CharExp.cN_mono K O h1 _ _ (sq_step k j)
      rw [SU2CharExp.cN_mul K 4] at hc
      have s := O.mul_le_mul_right _ _ _ hc (AreaLower.pw_nn K O Q hQ0 h1 (4 * (2 * k + 3) * (j + 1)))
      rw [show 4 * (2 * k + 3) * (j + 1) = 4 * (2 * k + 3) + 4 * (2 * k + 3) * j by lib_nat,
        GKS.pwR_add K Q (4 * (2 * k + 3))] at s ⊢
      generalize cN K ((2 * (k + 1 + (j + 1)) + 1) * (2 * (k + 1 + (j + 1)) + 1)) = b at s ⊢
      generalize cN K ((2 * (k + 1 + j) + 1) * (2 * (k + 1 + j) + 1)) = c at s ⊢
      generalize cN K 4 = f at s ⊢
      generalize pwR K Q (4 * (2 * k + 3)) = y at s ⊢
      generalize pwR K Q (4 * (2 * k + 3) * j) = z at s ⊢
      rw [show K.mul (K.mul f c) (K.mul y z) = K.mul (K.mul f y) (K.mul c z) by lib_ring] at s
      exact s) J
  rw [show 2 * (k + 1 + 0) + 1 = 2 * k + 3 by lib_nat, show 4 * (2 * k + 3) * 0 = 0 by lib_nat] at hg
  have e : K.mul (cN K ((2 * k + 3) * (2 * k + 3))) (pwR K Q 0) = cN K ((2 * k + 3) * (2 * k + 3)) := by
    show K.mul _ K.one = _
    lib_ring
  rw [e] at hg
  exact hg

theorem To_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k J : Nat) : O.le K.zero (To K Q k J) :=
  TripleE.sumN_nn K O _ (fun _ => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)) J

theorem To_two (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k J : Nat)
    (hρ : O.le (K.mul (two K) (K.mul (cN K 4) (pwR K Q (4 * (2 * k + 3))))) K.one) :
    O.le (To K Q k J) (K.mul (two K) (cN K ((2 * k + 3) * (2 * k + 3)))) := by
  have g := To_geo K O h1 Q hQ0 k J
  have hT := To_nn K O h1 Q hQ0 k J
  have g2 := O.mul_le_mul_right _ _ _ g (two_nn K O h1)
  have hr := O.mul_le_mul_right _ _ _ hρ hT
  have tw : two K = K.add K.one K.one := rfl
  rw [tw] at g2 hr ⊢
  generalize To K Q k J = T at g g2 hr hT ⊢
  generalize K.mul (cN K 4) (pwR K Q (4 * (2 * k + 3))) = ρ at g g2 hr
  generalize cN K ((2 * k + 3) * (2 * k + 3)) = c at g g2 ⊢
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ g2 hr)
    (O.le_refl (K.add (K.neg (K.mul (K.mul (K.add K.one K.one) ρ) T)) (K.neg T)))
  rw [show K.add (K.add (K.mul T (K.add K.one K.one)) (K.mul (K.mul (K.add K.one K.one) ρ) T))
        (K.add (K.neg (K.mul (K.mul (K.add K.one K.one) ρ) T)) (K.neg T)) = T by lib_ring,
    show K.add (K.add (K.mul (K.add c (K.mul ρ T)) (K.add K.one K.one)) (K.mul K.one T))
        (K.add (K.neg (K.mul (K.mul (K.add K.one K.one) ρ) T)) (K.neg T)) = K.mul (K.add K.one K.one) c by lib_ring] at s
  exact s

end HeatV2

#print axioms HeatV2.sq_le
#print axioms HeatV2.exp_tail
#print axioms HeatV2.head_le
#print axioms HeatV2.tail_le
#print axioms HeatV2.V2_split
#print axioms HeatV2.sq_step
#print axioms HeatV2.To_geo
#print axioms HeatV2.To_nn
#print axioms HeatV2.To_two
