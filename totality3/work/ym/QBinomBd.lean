/-
  ym/QBinomBd — T45, G44 (weights of the finite Jacobi product): for 0 ≤ q ≤ 1,
    [n,k]_q ≥ 0,  0 ≤ ∏_{m=a+1}^{a+k}(1−q^m) ≤ 1,  ∏ (1 − q^m) ≥ 1 − Σ q^m (Weierstrass),
  and (with N = k+u)  pr(u,k)·[2N,N] ≤ [2N,N+k]  — the central weight ratio g_k ≥ 1 − Σ_{m=u+1}^{u+k} q^m.
  Lean 4 core only, no axioms.
-/
import ym.QBinom
import ym.GridQ

namespace QBinomBd

open YMChain LinkIntegral QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem G_nn (h1 : O.le K.zero K.one) (q : R) (hq : O.le K.zero q) : ∀ n k, O.le K.zero (G K q n k)
  | 0, 0 => h1
  | 0, _ + 1 => O.le_refl _
  | _ + 1, 0 => h1
  | n + 1, k + 1 => by
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (AreaLower.pw_nn K O q hq h1 (k + 1)) (G_nn h1 q hq n (k + 1))) (G_nn h1 q hq n k)
    rw [K.zero_add] at this; exact this

theorem one_sub_nn (x : R) (hx : O.le x K.one) : O.le K.zero (K.add K.one (K.neg x)) := AltSum.le_sub K O _ _ hx
theorem one_sub_le (x : R) (hx : O.le K.zero x) : O.le (K.add K.one (K.neg x)) K.one := AltSum.sub_le K O _ _ hx

theorem pr_bd (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (a : Nat) :
    ∀ k, O.le K.zero (pr K q a k) ∧ O.le (pr K q a k) K.one
  | 0 => ⟨h1, O.le_refl _⟩
  | k + 1 => by
    obtain ⟨h0, h1'⟩ := pr_bd h1 q hq0 hq1 a k
    have x1 := Tail.pw_le_one K O h1 q hq0 hq1 (a + k + 1)
    have x0 := AreaLower.pw_nn K O q hq0 h1 (a + k + 1)
    have f0 := one_sub_nn K O _ x1
    have f1 := one_sub_le K O _ x0
    refine ⟨O.mul_nonneg _ _ h0 f0, ?_⟩
    have := O.mul_le_mul_right _ _ _ h1' f0
    rw [K.one_mul] at this; exact O.le_trans _ _ _ this f1

/-- Σ_{m=a+1}^{a+k} q^m -/
def sg (q : R) (a : Nat) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (sg q a k) (pwR K q (a + k + 1))

/-- **Weierstrass**: ∏(1 − q^m) ≥ 1 − Σ q^m -/
theorem weier (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (a : Nat) :
    ∀ k, O.le (K.add K.one (K.neg (sg K q a k))) (pr K q a k)
  | 0 => by show O.le (K.add K.one (K.neg K.zero)) K.one; rw [show K.add K.one (K.neg K.zero) = K.one by lib_ring]; exact O.le_refl _
  | k + 1 => by
    have ih := weier h1 q hq0 hq1 a k
    obtain ⟨_, p1⟩ := pr_bd K O h1 q hq0 hq1 a k
    have x0 := AreaLower.pw_nn K O q hq0 h1 (a + k + 1)
    show O.le (K.add K.one (K.neg (K.add (sg K q a k) (pwR K q (a + k + 1)))))
      (K.mul (pr K q a k) (K.add K.one (K.neg (pwR K q (a + k + 1)))))
    generalize pwR K q (a + k + 1) = x at x0 ⊢
    -- pr(1−x) = pr − pr·x ≥ pr − x ≥ 1 − S − x
    have s1 := O.mul_le_mul_right _ _ _ p1 x0
    rw [K.one_mul] at s1
    have s2 := O.add_le_add _ _ _ _ ih (O.le_refl (K.neg x))
    have s3 : O.le (K.add (pr K q a k) (K.neg x)) (K.add (pr K q a k) (K.neg (K.mul (pr K q a k) x))) := by
      have := O.add_le_add _ _ _ _ (O.le_refl (K.add (pr K q a k) (K.add (K.neg x) (K.neg (K.mul (pr K q a k) x))))) s1
      rw [show K.add (K.add (pr K q a k) (K.add (K.neg x) (K.neg (K.mul (pr K q a k) x)))) (K.mul (pr K q a k) x)
          = K.add (pr K q a k) (K.neg x) by lib_ring,
        show K.add (K.add (pr K q a k) (K.add (K.neg x) (K.neg (K.mul (pr K q a k) x)))) x
          = K.add (pr K q a k) (K.neg (K.mul (pr K q a k) x)) by lib_ring] at this
      exact this
    rw [show K.add K.one (K.neg (K.add (sg K q a k) x)) = K.add (K.add K.one (K.neg (sg K q a k))) (K.neg x) by lib_ring,
      show K.mul (pr K q a k) (K.add K.one (K.neg x)) = K.add (pr K q a k) (K.neg (K.mul (pr K q a k) x)) by lib_ring]
    exact O.le_trans _ _ _ s2 s3

/-- **central weight, lower bound**: pr(u,k)·[2N,N] ≤ [2N,N+k] (N = k+u) -/
theorem central_lo (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (k u : Nat) :
    O.le (K.mul (pr K q u k) (G K q (2 * (k + u)) (k + u))) (G K q (2 * (k + u)) (k + u + k)) := by
  rw [← central K q k u]
  obtain ⟨_, p1⟩ := pr_bd K O h1 q hq0 hq1 (k + u) k
  have := O.mul_le_mul_right _ _ _ p1 (G_nn K O h1 q hq0 (2 * (k + u)) (k + u + k))
  rw [K.one_mul] at this; exact this

theorem pw_ne_one (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (hne : q ≠ K.one) (m : Nat) :
    pwR K q (m + 1) ≠ K.one := by
  intro e
  have a := SmallQ.pw_anti K O h1 q hq0 hq1 1 m
  rw [show 1 + m = m + 1 by lib_nat, e, show pwR K q 1 = q by show K.mul K.one q = q; rw [K.one_mul]] at a
  exact hne (O.le_antisymm _ _ hq1 a)

theorem pr_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one)
    (hne : q ≠ K.one) (a : Nat) : ∀ k, pr K q a k ≠ K.zero
  | 0 => h10
  | k + 1 => by
    intro e
    have p0 := (pr_bd K O h1 q hq0 hq1 a k).1
    have z := O.pos_mul_eq_zero _ _ p0 (pr_ne h1 h10 q hq0 hq1 hne a k) e
    apply pw_ne_one K O h1 q hq0 hq1 hne (a + k)
    have := congrArg (fun t => K.add t (pwR K q (a + k + 1))) z
    show pwR K q (a + k + 1) = K.one
    have e2 : K.add (K.add K.one (K.neg (pwR K q (a + k + 1)))) (pwR K q (a + k + 1)) = K.one := by lib_ring
    rw [← e2]
    have e3 : K.add K.zero (pwR K q (a + k + 1)) = pwR K q (a + k + 1) := K.zero_add _
    exact (e3.symm.trans (this.symm)).symm.symm ▸ rfl

theorem pr_mono (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (u d : Nat) :
    ∀ k, O.le (pr K q u k) (pr K q (u + d) k)
  | 0 => O.le_refl _
  | k + 1 => by
    have ih := pr_mono h1 q hq0 hq1 u d k
    have x := SmallQ.pw_anti K O h1 q hq0 hq1 (u + k + 1) d
    rw [show u + k + 1 + d = u + d + k + 1 by lib_nat] at x
    have f : O.le (K.add K.one (K.neg (pwR K q (u + k + 1)))) (K.add K.one (K.neg (pwR K q (u + d + k + 1)))) := by
      have := O.add_le_add _ _ _ _ x (O.le_refl (K.add K.one (K.add (K.neg (pwR K q (u + k + 1))) (K.neg (pwR K q (u + d + k + 1))))))
      rw [show K.add (pwR K q (u + d + k + 1)) (K.add K.one (K.add (K.neg (pwR K q (u + k + 1))) (K.neg (pwR K q (u + d + k + 1)))))
          = K.add K.one (K.neg (pwR K q (u + k + 1))) by lib_ring,
        show K.add (pwR K q (u + k + 1)) (K.add K.one (K.add (K.neg (pwR K q (u + k + 1))) (K.neg (pwR K q (u + d + k + 1)))))
          = K.add K.one (K.neg (pwR K q (u + d + k + 1))) by lib_ring] at this
      exact this
    have f0 := one_sub_nn K O _ (Tail.pw_le_one K O h1 q hq0 hq1 (u + k + 1))
    have pN0 := (pr_bd K O h1 q hq0 hq1 (u + d) k).1
    have s1 := O.mul_le_mul_right _ _ _ ih f0
    have s2 := O.mul_le_mul_right _ _ _ f pN0
    rw [K.mul_comm (K.add K.one (K.neg (pwR K q (u + k + 1)))) (pr K q (u + d) k),
      K.mul_comm (K.add K.one (K.neg (pwR K q (u + d + k + 1)))) (pr K q (u + d) k)] at s2
    exact O.le_trans _ _ _ s1 s2

/-- **central weight, upper bound**: [2N,N+k] ≤ [2N,N] (q < 1) -/
theorem central_hi (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hq1 : O.le q K.one) (hne : q ≠ K.one) (k u : Nat) :
    O.le (G K q (2 * (k + u)) (k + u + k)) (G K q (2 * (k + u)) (k + u)) := by
  apply GridQ.cancel K O F (pr K q (k + u) k) _ _ (pr_bd K O h1 q hq0 hq1 _ k).1 (pr_ne K O h1 h10 q hq0 hq1 hne _ k)
  rw [central K q k u]
  have m := pr_mono K O h1 q hq0 hq1 u k k
  rw [show u + k = k + u by lib_nat] at m
  exact O.mul_le_mul_right _ _ _ m (G_nn K O h1 q hq0 _ _)

/-- [k+r, k]_q ≥ 1 for q ≥ 0 -/
theorem G_ge_one (h1 : O.le K.zero K.one) (q : R) (hq : O.le K.zero q) (r : Nat) : ∀ k, O.le K.one (G K q (k + r) k)
  | 0 => by rw [Nat.zero_add, G_zero]; exact O.le_refl _
  | k + 1 => by
    rw [show k + 1 + r = (k + r) + 1 by lib_nat]
    show O.le K.one (K.add (K.mul (pwR K q (k + 1)) (G K q (k + r) (k + 1))) (G K q (k + r) k))
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (AreaLower.pw_nn K O q hq h1 (k + 1)) (G_nn K O h1 q hq (k + r) (k + 1))) (G_ge_one h1 q hq r k)
    rw [K.zero_add] at this; exact this

end QBinomBd

#print axioms QBinomBd.weier
#print axioms QBinomBd.central_lo
#print axioms QBinomBd.central_hi
#print axioms QBinomBd.pr_ne
#print axioms QBinomBd.pr_mono
#print axioms QBinomBd.G_ge_one
