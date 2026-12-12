/-
  ym/HeatW2 — T45, G78m route (f), part 6e(e): the second window moment split at a cut k (0 ≤ Q ≤ 1):
    W₂(k+J) ≤ (2k)² · W₀(k+J) + 2 · Q^{(2k+2)²} · Σ_{j<J} (2(k+1+j))² · Q^{8(k+1)j},
  W₀(p) = Σ_{c≤p} μ_{2c} Q^{(2c)²},  W₂(p) = Σ_{c≤p} μ_{2c} (2c)² Q^{(2c)²}  (HeatFac2).
  Head c ≤ k: (2c)² ≤ (2k)².  Tail c = k+1+j: (2c)² ≥ (2k+2)² + 8(k+1)j, and the tail part of W₀ is dropped (≥ 0).
  Lean 4 core only, no axioms.
-/
import ym.TailAB

namespace HeatW2

open YMChain LinkIntegral SU2Char MigdalCone HeatFac2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def two : R := K.add K.one K.one

def Tl (Q : R) (k J : Nat) : R :=
  QBinom.sumN K (fun j => K.mul (cN K (2 * (k + 1 + j) * (2 * (k + 1 + j)))) (pwR K Q (8 * (k + 1) * j))) J

theorem mu_nn (h1 : O.le K.zero K.one) : ∀ n, O.le K.zero (mu K n)
  | 0 => h1
  | _ + 1 => by
    have h := O.add_le_add _ _ _ _ h1 h1
    rw [DetChain.add_zero'] at h
    exact h

theorem sq_le (c k : Nat) (h : c < k + 1) : 2 * c * (2 * c) ≤ 2 * k * (2 * k) := by
  have h2 : 2 * c ≤ 2 * k := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h)
  exact Nat.mul_le_mul h2 h2

theorem exp_tail (k j : Nat) :
    2 * (k + 1) * (2 * (k + 1)) + 8 * (k + 1) * j ≤ 2 * (k + 1 + j) * (2 * (k + 1 + j)) := by
  rw [show 2 * (k + 1 + j) * (2 * (k + 1 + j)) = 2 * (k + 1) * (2 * (k + 1)) + 8 * (k + 1) * j + 4 * (j * j) by lib_nat]
  exact Nat.le_add_right _ _

theorem head_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k : Nat) :
    O.le (QBinom.sumN K (fun c => K.mul (mu K (2 * c)) (K.mul (cN K (2 * c * (2 * c))) (pwR K Q (2 * c * (2 * c))))) (k + 1))
      (K.mul (cN K (2 * k * (2 * k))) (QBinom.sumN K (fun c => K.mul (mu K (2 * c)) (pwR K Q (2 * c * (2 * c)))) (k + 1))) := by
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ (k + 1) (fun c hc => by
    have hc' := SU2CharExp.cN_mono K O h1 _ _ (sq_le c k hc)
    have hx := O.mul_nonneg _ _ (mu_nn K O h1 (2 * c)) (AreaLower.pw_nn K O Q hQ0 h1 (2 * c * (2 * c)))
    have s := O.mul_le_mul_right _ _ _ hc' hx
    generalize cN K (2 * c * (2 * c)) = a at s ⊢
    generalize cN K (2 * k * (2 * k)) = b at s ⊢
    generalize mu K (2 * c) = m at s ⊢
    generalize pwR K Q (2 * c * (2 * c)) = x at s ⊢
    rw [show K.mul m (K.mul a x) = K.mul a (K.mul m x) by lib_ring]
    exact s)

theorem two_nn (h1 : O.le K.zero K.one) : O.le K.zero (two K) := by
  have h := O.add_le_add _ _ _ _ h1 h1
  rw [DetChain.add_zero'] at h
  exact h

theorem mu_two (k i : Nat) : mu K (2 * (k + 1 + i)) = two K := by
  rw [show 2 * (k + 1 + i) = (2 * k + 2 * i + 1) + 1 by lib_nat]
  rfl

theorem tail_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat) :
    O.le (QBinom.sumN K (fun i => K.mul (mu K (2 * (k + 1 + i)))
        (K.mul (cN K (2 * (k + 1 + i) * (2 * (k + 1 + i)))) (pwR K Q (2 * (k + 1 + i) * (2 * (k + 1 + i)))))) J)
      (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J))) := by
  show O.le _ (K.mul _ (K.mul _ (QBinom.sumN K _ J)))
  rw [← QBinom.sumN_mul, ← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ J (fun i _ => by
    show O.le (K.mul (mu K (2 * (k + 1 + i)))
        (K.mul (cN K (2 * (k + 1 + i) * (2 * (k + 1 + i)))) (pwR K Q (2 * (k + 1 + i) * (2 * (k + 1 + i))))))
      (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1))))
        (K.mul (cN K (2 * (k + 1 + i) * (2 * (k + 1 + i)))) (pwR K Q (8 * (k + 1) * i)))))
    rw [mu_two]
    have hq := ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (exp_tail k i)
    rw [GKS.pwR_add K Q (2 * (k + 1) * (2 * (k + 1)))] at hq
    have hc := O.mul_nonneg _ _ (two_nn K O h1) (SU2CharExp.cN_nn K O h1 (2 * (k + 1 + i) * (2 * (k + 1 + i))))
    have s := O.mul_le_mul_right _ _ _ hq hc
    generalize two K = t at s ⊢
    generalize cN K (2 * (k + 1 + i) * (2 * (k + 1 + i))) = a at s ⊢
    generalize pwR K Q (2 * (k + 1 + i) * (2 * (k + 1 + i))) = x at s ⊢
    generalize pwR K Q (2 * (k + 1) * (2 * (k + 1))) = y at s ⊢
    generalize pwR K Q (8 * (k + 1) * i) = z at s ⊢
    rw [show K.mul t (K.mul a x) = K.mul x (K.mul t a) by lib_ring,
      show K.mul t (K.mul y (K.mul a z)) = K.mul (K.mul y z) (K.mul t a) by lib_ring]
    exact s)

theorem fin_step (a H G E X : R) (hX : O.le X (K.add (K.mul a H) E)) (hG : O.le K.zero G) (ha : O.le K.zero a) :
    O.le X (K.add (K.mul a (K.add H G)) E) := by
  have h := O.mul_le_mul_right _ _ _ hG ha
  rw [show K.mul K.zero a = K.zero by lib_ring] at h
  have h2 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.le_refl (K.mul a H)) h) (O.le_refl E)
  rw [show K.add (K.add (K.mul a H) K.zero) E = K.add (K.mul a H) E by lib_ring,
    show K.add (K.add (K.mul a H) (K.mul G a)) E = K.add (K.mul a (K.add H G)) E by lib_ring] at h2
  exact O.le_trans _ _ _ hX h2

/-- **the second window moment, split at k** -/
theorem W2_split (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J : Nat) :
    O.le (W2 K Q (k + J))
      (K.add (K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)))) := by
  show O.le (QBinom.sumN K _ (k + J + 1)) (K.add (K.mul _ (QBinom.sumN K _ (k + J + 1))) _)
  rw [show k + J + 1 = (k + 1) + J by lib_nat, ThetaDup4.sumN_split K _ (k + 1) J, ThetaDup4.sumN_split K _ (k + 1) J]
  exact fin_step K O _ _ _ _ _ (O.add_le_add _ _ _ _ (head_le K O h1 Q hQ0 k) (tail_le K O h1 Q hQ0 hQ1 k J))
    (TripleE.sumN_nn K O _ (fun i => O.mul_nonneg _ _ (mu_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)) J)
    (SU2CharExp.cN_nn K O h1 _)

end HeatW2

#print axioms HeatW2.mu_nn
#print axioms HeatW2.sq_le
#print axioms HeatW2.exp_tail
#print axioms HeatW2.head_le
#print axioms HeatW2.two_nn
#print axioms HeatW2.mu_two
#print axioms HeatW2.tail_le
#print axioms HeatW2.fin_step
#print axioms HeatW2.W2_split
