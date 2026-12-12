/-
  ym/SecondRingAlg2 — T45, G45 (algebraic closing step, coarse form). For c ≥ 0 with c₀ ≠ 0,
    3c₀c_{j+3} ≤ c₁c_{j+2} (all j),  4c₂ ≤ c₁,  4c₁ ≤ c₀,
  and A_M = Σ_{j<M} c_j c_{j+1}, B_M = Σ_{j<M} c_j², we get 2c₀A_M² ≤ c₁B_M² for every M.
  (48c₀A ≤ c₁(51c₀² + 16B) by induction, then 67, squaring, 4c₁ ≤ c₀.) Lean 4 core only, no axioms.
-/
import ym.SecondRingAlg
import ym.SecondRingC1

namespace SecondRingAlg2

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def A (c : Nat → R) (M : Nat) : R := sumN K (fun j => K.mul (c j) (c (j + 1))) M
def B (c : Nat → R) (M : Nat) : R := sumN K (fun j => K.mul (c j) (c j)) M

theorem sum_bound (h1 : O.le K.zero K.one) (c : Nat → R) (hc : ∀ j, O.le K.zero (c j))
    (ha : ∀ j, O.le (K.mul (cN K 3) (K.mul (c 0) (c (j + 3)))) (K.mul (c 1) (c (j + 2))))
    (hb : O.le (K.mul (cN K 4) (c 2)) (c 1)) (hd : O.le (K.mul (cN K 4) (c 1)) (c 0)) : ∀ M,
    O.le (K.mul (cN K 48) (K.mul (c 0) (A K c (M + 2))))
      (K.mul (c 1) (K.add (K.mul (cN K 51) (K.mul (c 0) (c 0))) (K.mul (cN K 16) (B K c (M + 2)))))
  | 0 => by
    show O.le (K.mul (cN K 48) (K.mul (c 0) (K.add (K.add K.zero (K.mul (c 0) (c 1))) (K.mul (c 1) (c 2)))))
      (K.mul (c 1) (K.add (K.mul (cN K 51) (K.mul (c 0) (c 0)))
        (K.mul (cN K 16) (K.add (K.add K.zero (K.mul (c 0) (c 0))) (K.mul (c 1) (c 1))))))
    have n0 := hc 0; have n1 := hc 1
    -- 48 c₀c₁c₂ ≤ 12 c₀c₁² ≤ 3 c₁c₀²
    have s1 := O.mul_le_mul_right _ _ (K.mul (cN K 12) (K.mul (c 0) (c 1))) hb
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 12) (O.mul_nonneg _ _ n0 n1))
    have s2 := O.mul_le_mul_right _ _ (K.mul (cN K 3) (K.mul (c 0) (c 1))) hd
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) (O.mul_nonneg _ _ n0 n1))
    have s12 := O.le_trans _ _ _ s1 (by
      rw [show K.mul (c 1) (K.mul (cN K 12) (K.mul (c 0) (c 1))) = K.mul (K.mul (cN K 4) (c 1)) (K.mul (cN K 3) (K.mul (c 0) (c 1))) by
        unfold cN; lib_ring]; exact s2)
    have pos : O.le K.zero (K.mul (c 1) (K.add (K.mul (cN K 16) (K.mul (c 0) (c 0))) (K.mul (cN K 16) (K.mul (c 1) (c 1))))) :=
      O.mul_nonneg _ _ n1 (by
        have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 16) (O.mul_nonneg _ _ n0 n0))
          (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 16) (O.mul_nonneg _ _ n1 n1))
        rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this)
    have t := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 48) (K.mul (c 0) (K.mul (c 0) (c 1))))) s12) pos
    rw [show K.add (K.add (K.mul (cN K 48) (K.mul (c 0) (K.mul (c 0) (c 1)))) (K.mul (K.mul (cN K 4) (c 2)) (K.mul (cN K 12) (K.mul (c 0) (c 1))))) K.zero
        = K.mul (cN K 48) (K.mul (c 0) (K.add (K.add K.zero (K.mul (c 0) (c 1))) (K.mul (c 1) (c 2)))) by unfold cN; lib_ring,
      show K.add (K.add (K.mul (cN K 48) (K.mul (c 0) (K.mul (c 0) (c 1)))) (K.mul (c 0) (K.mul (cN K 3) (K.mul (c 0) (c 1)))))
          (K.mul (c 1) (K.add (K.mul (cN K 16) (K.mul (c 0) (c 0))) (K.mul (cN K 16) (K.mul (c 1) (c 1)))))
        = K.mul (c 1) (K.add (K.mul (cN K 51) (K.mul (c 0) (c 0)))
            (K.mul (cN K 16) (K.add (K.add K.zero (K.mul (c 0) (c 0))) (K.mul (c 1) (c 1))))) by unfold cN; lib_ring] at t
    exact t
  | M + 1 => by
    have ih := sum_bound h1 c hc ha hb hd M
    have ht := O.mul_le_mul_right _ _ (K.mul (cN K 16) (c (M + 2))) (ha M)
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 16) (hc _))
    have := O.add_le_add _ _ _ _ ih ht
    show O.le (K.mul (cN K 48) (K.mul (c 0) (K.add (A K c (M + 2)) (K.mul (c (M + 2)) (c (M + 3))))))
      (K.mul (c 1) (K.add (K.mul (cN K 51) (K.mul (c 0) (c 0))) (K.mul (cN K 16) (K.add (B K c (M + 2)) (K.mul (c (M + 2)) (c (M + 2)))))))
    generalize A K c (M + 2) = a at this ⊢
    generalize B K c (M + 2) = b at this ⊢
    rw [show K.add (K.mul (cN K 48) (K.mul (c 0) a)) (K.mul (K.mul (cN K 3) (K.mul (c 0) (c (M + 3)))) (K.mul (cN K 16) (c (M + 2))))
        = K.mul (cN K 48) (K.mul (c 0) (K.add a (K.mul (c (M + 2)) (c (M + 3))))) by unfold cN; lib_ring,
      show K.add (K.mul (c 1) (K.add (K.mul (cN K 51) (K.mul (c 0) (c 0))) (K.mul (cN K 16) b))) (K.mul (K.mul (c 1) (c (M + 2))) (K.mul (cN K 16) (c (M + 2))))
        = K.mul (c 1) (K.add (K.mul (cN K 51) (K.mul (c 0) (c 0))) (K.mul (cN K 16) (K.add b (K.mul (c (M + 2)) (c (M + 2)))))) by lib_ring] at this
    exact this

theorem B_ge (h1 : O.le K.zero K.one) (c : Nat → R) (hc : ∀ j, O.le K.zero (c j)) (M : Nat) :
    O.le (K.mul (c 0) (c 0)) (B K c (M + 1)) := by
  unfold B; rw [sumN_shift]
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (c 0) (c 0)))
    (SecondRingC1.sumN_nn K O (fun j => K.mul (c (j + 1)) (c (j + 1))) (fun j => O.mul_nonneg _ _ (hc _) (hc _)) M)
  rw [show K.add (K.mul (c 0) (c 0)) K.zero = K.mul (c 0) (c 0) by lib_ring] at this; exact this

/-- closing: from 48 c₀ A ≤ 67 c₁ B and 4c₁ ≤ c₀ to 2c₀A² ≤ c₁B² -/
theorem close (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c0 c1 a b : R) (hc0 : O.le K.zero c0) (hc00 : c0 ≠ K.zero)
    (hc1 : O.le K.zero c1) (ha0 : O.le K.zero a) (hb0 : O.le K.zero b)
    (h : O.le (K.mul (cN K 48) (K.mul c0 a)) (K.mul (cN K 67) (K.mul c1 b))) (hd : O.le (K.mul (cN K 4) c1) c0) :
    O.le (K.mul (cN K 2) (K.mul c0 (K.mul a a))) (K.mul c1 (K.mul b b)) := by
  have y0 : O.le K.zero (K.mul c1 b) := O.mul_nonneg _ _ hc1 hb0
  -- 5 c₀ a ≤ 7 c₁ b
  have h5 : O.le (K.mul (cN K 5) (K.mul c0 a)) (K.mul (cN K 7) (K.mul c1 b)) := by
    have t := O.mul_le_mul_right _ _ (cN K 5) h (SU2CharExp.cN_nn K O h1 5)
    have m := O.mul_le_mul_right _ _ (K.mul c1 b) (SU2CharExp.cN_mono K O h1 335 336 (Nat.le_succ 335)) y0
    have t2 := O.le_trans _ _ _ t (by
      rw [show K.mul (K.mul (cN K 67) (K.mul c1 b)) (cN K 5) = K.mul (cN K 335) (K.mul c1 b) by unfold cN; lib_ring]; exact m)
    rw [show K.mul (K.mul (cN K 48) (K.mul c0 a)) (cN K 5) = K.mul (K.mul (cN K 5) (K.mul c0 a)) (cN K 48) by lib_ring,
      show K.mul (cN K 336) (K.mul c1 b) = K.mul (K.mul (cN K 7) (K.mul c1 b)) (cN K 48) by unfold cN; lib_ring] at t2
    exact O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 48) (GridQ.cN_pos K O h1 h10 47) t2
  have hq := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 5) (O.mul_nonneg _ _ hc0 ha0)) h5
  have h8 := O.mul_le_mul_right _ _ (K.mul (cN K 8) c0) hq (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) hc0)
  have hx := O.mul_le_mul_right _ _ (K.mul (cN K 98) (K.mul c0 (K.mul c1 (K.mul b b)))) hd
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 98) (O.mul_nonneg _ _ hc0 (O.mul_nonneg _ _ hc1 (O.mul_nonneg _ _ hb0 hb0))))
  have hm := O.mul_le_mul_right _ _ (K.mul (K.mul c0 c0) (K.mul c1 (K.mul b b)))
    (SU2CharExp.cN_mono K O h1 98 100 (Nat.le_succ_of_le (Nat.le_succ 98)))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ hc0 hc0) (O.mul_nonneg _ _ hc1 (O.mul_nonneg _ _ hb0 hb0)))
  rw [show K.mul (K.mul (K.mul (cN K 7) (K.mul c1 b)) (K.mul (cN K 7) (K.mul c1 b))) (K.mul (cN K 8) c0)
      = K.mul (K.mul (cN K 4) c1) (K.mul (cN K 98) (K.mul c0 (K.mul c1 (K.mul b b)))) by unfold cN; lib_ring] at h8
  have t := O.le_trans _ _ _ (O.le_trans _ _ _ h8 hx) (by
    rw [show K.mul c0 (K.mul (cN K 98) (K.mul c0 (K.mul c1 (K.mul b b))))
      = K.mul (cN K 98) (K.mul (K.mul c0 c0) (K.mul c1 (K.mul b b))) by lib_ring]; exact hm)
  rw [show K.mul (K.mul (K.mul (cN K 5) (K.mul c0 a)) (K.mul (cN K 5) (K.mul c0 a))) (K.mul (cN K 8) c0)
      = K.mul (K.mul (cN K 2) (K.mul c0 (K.mul a a))) (K.mul (cN K 100) (K.mul c0 c0)) by unfold cN; lib_ring,
    show K.mul (cN K 100) (K.mul (K.mul c0 c0) (K.mul c1 (K.mul b b)))
      = K.mul (K.mul c1 (K.mul b b)) (K.mul (cN K 100) (K.mul c0 c0)) by lib_ring] at t
  exact O.pos_cancel _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 100) (O.mul_nonneg _ _ hc0 hc0))
    (SecondRingAlg.mul_ne K O _ _ (SU2CharExp.cN_nn K O h1 100) (GridQ.cN_pos K O h1 h10 99)
      (SecondRingAlg.mul_ne K O _ _ hc0 hc00 hc00)) t

/-- **2 c₀ A_M² ≤ c₁ B_M² for every M** -/
theorem alg_full (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c : Nat → R) (hc : ∀ j, O.le K.zero (c j))
    (hc00 : c 0 ≠ K.zero)
    (ha : ∀ j, O.le (K.mul (cN K 3) (K.mul (c 0) (c (j + 3)))) (K.mul (c 1) (c (j + 2))))
    (hb : O.le (K.mul (cN K 4) (c 2)) (c 1)) (hd : O.le (K.mul (cN K 4) (c 1)) (c 0)) (M : Nat) :
    O.le (K.mul (cN K 2) (K.mul (c 0) (K.mul (A K c M) (A K c M)))) (K.mul (c 1) (K.mul (B K c M) (B K c M))) := by
  have hA : ∀ M, O.le K.zero (A K c M) := fun M =>
    SecondRingC1.sumN_nn K O _ (fun j => O.mul_nonneg _ _ (hc _) (hc _)) M
  have hB : ∀ M, O.le K.zero (B K c M) := fun M =>
    SecondRingC1.sumN_nn K O _ (fun j => O.mul_nonneg _ _ (hc _) (hc _)) M
  cases M with
  | zero =>
    show O.le (K.mul (cN K 2) (K.mul (c 0) (K.mul K.zero K.zero))) (K.mul (c 1) (K.mul K.zero K.zero))
    rw [show K.mul (cN K 2) (K.mul (c 0) (K.mul K.zero K.zero)) = K.zero by lib_ring,
      show K.mul (c 1) (K.mul K.zero K.zero) = K.zero by lib_ring]; exact O.le_refl _
  | succ M =>
    cases M with
    | zero =>
      show O.le (K.mul (cN K 2) (K.mul (c 0) (K.mul (K.add K.zero (K.mul (c 0) (c 1))) (K.add K.zero (K.mul (c 0) (c 1))))))
        (K.mul (c 1) (K.mul (K.add K.zero (K.mul (c 0) (c 0))) (K.add K.zero (K.mul (c 0) (c 0)))))
      -- 2c₁ ≤ 4c₁ ≤ c₀, times c₀³c₁
      have h2 : O.le (K.mul (cN K 2) (c 1)) (c 0) := O.le_trans _ _ _
        (O.mul_le_mul_right _ _ (c 1) (SU2CharExp.cN_mono K O h1 2 4 (Nat.le_succ_of_le (Nat.le_succ 2))) (hc 1)) hd
      have t := O.mul_le_mul_right _ _ (K.mul (c 1) (K.mul (c 0) (K.mul (c 0) (c 0)))) h2
        (O.mul_nonneg _ _ (hc 1) (O.mul_nonneg _ _ (hc 0) (O.mul_nonneg _ _ (hc 0) (hc 0))))
      rw [show K.mul (K.mul (cN K 2) (c 1)) (K.mul (c 1) (K.mul (c 0) (K.mul (c 0) (c 0))))
          = K.mul (cN K 2) (K.mul (c 0) (K.mul (K.add K.zero (K.mul (c 0) (c 1))) (K.add K.zero (K.mul (c 0) (c 1))))) by lib_ring,
        show K.mul (c 0) (K.mul (c 1) (K.mul (c 0) (K.mul (c 0) (c 0))))
          = K.mul (c 1) (K.mul (K.add K.zero (K.mul (c 0) (c 0))) (K.add K.zero (K.mul (c 0) (c 0)))) by lib_ring] at t
      exact t
    | succ M =>
      have sb := sum_bound K O h1 c hc ha hb hd M
      have bg := B_ge K O h1 c hc (M + 1)
      have e : O.le (K.mul (c 1) (K.add (K.mul (cN K 51) (K.mul (c 0) (c 0))) (K.mul (cN K 16) (B K c (M + 2)))))
          (K.mul (cN K 67) (K.mul (c 1) (B K c (M + 2)))) := by
        have := O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ (cN K 51) bg (SU2CharExp.cN_nn K O h1 51))
          (O.le_refl (K.mul (cN K 16) (B K c (M + 2))))
        have := O.mul_le_mul_right _ _ (c 1) this (hc 1)
        rw [show K.mul (K.add (K.mul (K.mul (c 0) (c 0)) (cN K 51)) (K.mul (cN K 16) (B K c (M + 2)))) (c 1)
            = K.mul (c 1) (K.add (K.mul (cN K 51) (K.mul (c 0) (c 0))) (K.mul (cN K 16) (B K c (M + 2)))) by lib_ring,
          show K.mul (K.add (K.mul (B K c (M + 2)) (cN K 51)) (K.mul (cN K 16) (B K c (M + 2)))) (c 1)
            = K.mul (cN K 67) (K.mul (c 1) (B K c (M + 2))) by unfold cN; lib_ring] at this
        exact this
      exact close K O h1 h10 (c 0) (c 1) _ _ (hc 0) hc00 (hc 1) (hA _) (hB _) (O.le_trans _ _ _ sb e) hd

end SecondRingAlg2

#print axioms SecondRingAlg2.sum_bound
#print axioms SecondRingAlg2.B_ge
#print axioms SecondRingAlg2.close
#print axioms SecondRingAlg2.alg_full
