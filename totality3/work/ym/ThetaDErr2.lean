/-
  ym/ThetaDErr2 — T45, G78m route (f), part 5e: the bound for one ε-part box term (pure R).
  With d + W = N, Y = y^{2d²}, c = 2d², a₁ = A_{W+1,d}(y^{2c²}), a₂ = A_{W+1,d}(2c² y^{2c²}):
      |2 σ σ₀ (Y a₂ + c Y a₁)| ≤ 2 · Mn(N) · y^{(N+1)²},   Mn(N) = (N+1)·2(N+1)² + 2N²       (dcore)
  Lean 4 core only, no axioms.
-/
import ym.ThetaDErr

namespace ThetaDErr2

open YMChain LinkIntegral SU2Char ThetaDup3 ThetaDup5 ThetaDErr

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 2c² y^{2c²} -/
def f2d (y : R) (c : Nat) : R := K.mul (cN K (2 * (c * c))) (pwR K y (2 * (c * c)))

def Mn (N : Nat) : Nat := (N + 1) * (2 * ((N + 1) * (N + 1))) + 2 * (N * N)

theorem mul_mono (a b c d : R) (hb : O.le K.zero b) (hc : O.le K.zero c) (h1 : O.le a c) (h2 : O.le b d) :
    O.le (K.mul a b) (K.mul c d) := by
  have s1 := O.mul_le_mul_right _ _ _ h1 hb
  have s2 := O.mul_le_mul_right _ _ _ h2 hc
  rw [K.mul_comm b c, K.mul_comm d c] at s2
  exact O.le_trans _ _ _ s1 s2

theorem mul_bnd (c u x : R) (hc : O.le K.zero c) (h : O.le (K.neg u) x ∧ O.le x u) :
    O.le (K.neg (K.mul c u)) (K.mul c x) ∧ O.le (K.mul c x) (K.mul c u) := by
  have s1 := O.mul_le_mul_right _ _ _ h.1 hc
  have s2 := O.mul_le_mul_right _ _ _ h.2 hc
  rw [show K.mul (K.neg u) c = K.neg (K.mul c u) by lib_ring, K.mul_comm x c] at s1
  rw [K.mul_comm x c, K.mul_comm u c] at s2
  exact ⟨s1, s2⟩

theorem neg_bnd (u x : R) (h : O.le (K.neg u) x ∧ O.le x u) : O.le (K.neg u) (K.neg x) ∧ O.le (K.neg x) u := by
  refine ⟨Signed.neg_le_neg K O _ _ h.2, ?_⟩
  have c := Signed.neg_le_neg K O _ _ h.1
  rw [AltDiff.neg_neg'] at c
  exact c

theorem widen (u v x : R) (h : O.le (K.neg u) x ∧ O.le x u) (huv : O.le u v) : O.le (K.neg v) x ∧ O.le x v :=
  ⟨O.le_trans _ _ _ (Signed.neg_le_neg K O _ _ huv) h.1, O.le_trans _ _ _ h.2 huv⟩

/-- **one ε-part box term** -/
theorem dcore (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (d W n0 : Nat) :
    O.le (K.neg (K.mul (AltDiff.two K) (K.mul (cN K (Mn (d + W))) (pwR K y ((d + W + 1) * (d + W + 1))))))
      (K.neg (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) (K.mul (AltDiff.sg K n0)
        (K.add (K.mul (pwR K y (2 * (d * d))) (altT K (f2d K y) (W + 1) d))
          (K.mul (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) (altT K (f2 K y) (W + 1) d)))))))
    ∧ O.le (K.neg (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) (K.mul (AltDiff.sg K n0)
        (K.add (K.mul (pwR K y (2 * (d * d))) (altT K (f2d K y) (W + 1) d))
          (K.mul (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) (altT K (f2 K y) (W + 1) d)))))))
      (K.mul (AltDiff.two K) (K.mul (cN K (Mn (d + W))) (pwR K y ((d + W + 1) * (d + W + 1))))) := by
  have hdec : ∀ c, O.le (f2 K y (c + 1)) (f2 K y c) := fun c =>
    ConeBound.pw_anti K O h1 y hy0 hy1 _ _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_succ c) (Nat.le_succ c)))
  have hnn : ∀ c, O.le K.zero (f2 K y c) := fun c => pw_nn K O y hy0 h1 _
  have hA1 := altT_bnd K O (f2 K y) hdec hnn d (W + 1)
  -- H = 2(N+1)² y^{2(W+1)²} dominates the derivative terms on [W+1, W+d]
  have hb : ∀ i, i < d → O.le K.zero (f2d K y (W + 1 + i)) ∧
      O.le (f2d K y (W + 1 + i)) (K.mul (cN K (2 * ((d + W + 1) * (d + W + 1)))) (pwR K y (2 * ((W + 1) * (W + 1))))) := by
    intro i hi
    have hc : W + 1 + i ≤ d + W + 1 := by
      rw [show d + W + 1 = W + 1 + d by lib_nat]
      exact Nat.add_le_add_left (Nat.le_of_lt hi) _
    refine ⟨O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (pw_nn K O y hy0 h1 _), ?_⟩
    apply mul_mono K O _ _ _ _ (pw_nn K O y hy0 h1 _) (SU2CharExp.cN_nn K O h1 _)
    · exact cN_le K O h1 _ _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hc hc))
    · exact ConeBound.pw_anti K O h1 y hy0 hy1 _ _
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hA2 := altT_crude K O (f2d K y) _ d (W + 1) hb
  have hY := pw_nn K O y hy0 h1 (2 * (d * d))
  have hcY : O.le K.zero (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hY
  generalize altT K (f2d K y) (W + 1) d = a2 at hA2 ⊢
  generalize altT K (f2 K y) (W + 1) d = a1 at hA1 ⊢
  -- X = Y a₂ + cY a₁ ∈ ±U
  have b1 := mul_bnd K O _ _ _ hY hA2
  have b2l : O.le K.zero (K.mul (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) a1) := O.mul_nonneg _ _ hcY hA1.1
  have b2u := O.mul_le_mul_right _ _ _ hA1.2 hcY
  rw [K.mul_comm a1, K.mul_comm (f2 K y (W + 1))] at b2u
  have hU0 : O.le K.zero (K.mul (pwR K y (2 * (d * d)))
      (K.mul (cN K d) (K.mul (cN K (2 * ((d + W + 1) * (d + W + 1)))) (pwR K y (2 * ((W + 1) * (W + 1))))))) :=
    O.mul_nonneg _ _ hY (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _)
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (pw_nn K O y hy0 h1 _)))
  generalize hHd : K.mul (pwR K y (2 * (d * d)))
      (K.mul (cN K d) (K.mul (cN K (2 * ((d + W + 1) * (d + W + 1)))) (pwR K y (2 * ((W + 1) * (W + 1)))))) = P at b1 hU0
  generalize hQd : K.mul (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) (f2 K y (W + 1)) = Q at b2u
  have hQ0 : O.le K.zero Q := O.le_trans _ _ _ b2l b2u
  have hX : O.le (K.neg (K.add P Q)) (K.add (K.mul (pwR K y (2 * (d * d))) a2)
        (K.mul (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) a1))
      ∧ O.le (K.add (K.mul (pwR K y (2 * (d * d))) a2) (K.mul (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) a1))
        (K.add P Q) := by
    constructor
    · have s := O.add_le_add _ _ _ _ b1.1 b2l
      rw [DetChain.add_zero'] at s
      apply O.le_trans _ _ _ _ s
      apply ThetaLow.le_of_sub K O
      rw [show K.add (K.neg P) (K.neg (K.neg (K.add P Q))) = Q by lib_ring]
      exact hQ0
    · exact O.add_le_add _ _ _ _ b1.2 b2u
  -- P + Q ≤ Mn(N) y^{(N+1)²}
  have hPQ : O.le (K.add P Q) (K.mul (cN K (Mn (d + W))) (pwR K y ((d + W + 1) * (d + W + 1)))) := by
    rw [← hHd, ← hQd]
    unfold f2
    have e : K.add (K.mul (pwR K y (2 * (d * d)))
          (K.mul (cN K d) (K.mul (cN K (2 * ((d + W + 1) * (d + W + 1)))) (pwR K y (2 * ((W + 1) * (W + 1)))))))
        (K.mul (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) (pwR K y (2 * ((W + 1) * (W + 1)))))
        = K.mul (cN K (d * (2 * ((d + W + 1) * (d + W + 1))) + 2 * (d * d)))
            (pwR K y (2 * (d * d) + 2 * ((W + 1) * (W + 1)))) := by
      rw [cN_add K (d * (2 * ((d + W + 1) * (d + W + 1)))) (2 * (d * d)),
        SU2CharExp.cN_mul K d (2 * ((d + W + 1) * (d + W + 1))), GKS.pwR_add K y (2 * (d * d)) (2 * ((W + 1) * (W + 1)))]
      generalize pwR K y (2 * (d * d)) = A; generalize pwR K y (2 * ((W + 1) * (W + 1))) = B
      generalize cN K d = C; generalize cN K (2 * ((d + W + 1) * (d + W + 1))) = Dd; generalize cN K (2 * (d * d)) = Ee
      lib_ring
    rw [e]
    apply mul_mono K O _ _ _ _ (pw_nn K O y hy0 h1 _) (SU2CharExp.cN_nn K O h1 _)
    · apply cN_le K O h1
      unfold Mn
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right d W) (Nat.le_succ _))
      · exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_add_right d W) (Nat.le_add_right d W))
    · exact ConeBound.pw_anti K O h1 y hy0 hy1 _ _ (exp_le d W)
  have hX2 := widen K O _ _ _ hX hPQ
  have h3 := AltDiff.sg_bnd K O _ _ hX2.1 hX2.2 n0
  have h4 := AltDiff.sg_bnd K O _ _ h3.1 h3.2 (W + 1)
  have h5 := mul_bnd K O _ _ _ (two_nn K O h1) h4
  exact neg_bnd K O _ _ h5

end ThetaDErr2

#print axioms ThetaDErr2.mul_mono
#print axioms ThetaDErr2.mul_bnd
#print axioms ThetaDErr2.neg_bnd
#print axioms ThetaDErr2.widen
#print axioms ThetaDErr2.dcore
