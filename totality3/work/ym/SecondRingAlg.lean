/-
  ym/SecondRingAlg — T45, G45b (algebraic closing step of the second ring, small Q).
  If c₀ > 0, c₁ ≥ 0, 3c₀A ≤ c₁(3c₀² + B), c₀² ≤ B and 32c₁ ≤ 9c₀, then 2c₀A² ≤ c₁B².
  (The first hypothesis follows from the ratio bound 3c₀c_{n+1} ≤ c₁c_n for n ≥ 1, G45a.)
  Lean 4 core only, no axioms.
-/
import ym.SecondRing

namespace SecondRingAlg

open SU2Char YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sq_mono (x y : R) (hx : O.le K.zero x) (h : O.le x y) : O.le (K.mul x x) (K.mul y y) := by
  have h1 := O.mul_le_mul_right x y x h hx
  have h2 := O.mul_le_mul_right x y y h (O.le_trans _ _ _ hx h)
  rw [K.mul_comm y x] at h1
  exact O.le_trans _ _ _ h1 h2

theorem mul_ne (a b : R) (ha : O.le K.zero a) (ha0 : a ≠ K.zero) (hb0 : b ≠ K.zero) : K.mul a b ≠ K.zero :=
  fun e => hb0 (O.pos_mul_eq_zero a b ha ha0 e)

theorem second_ring_alg (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c0 c1 A B : R)
    (hc0 : O.le K.zero c0) (hc00 : c0 ≠ K.zero) (hc1 : O.le K.zero c1) (hA0 : O.le K.zero A)
    (hA : O.le (K.mul (cN K 3) (K.mul c0 A)) (K.mul c1 (K.add (K.mul (cN K 3) (K.mul c0 c0)) B)))
    (hB : O.le (K.mul c0 c0) B) (hE : O.le (K.mul (cN K 32) c1) (K.mul (cN K 9) c0)) :
    O.le (K.mul (cN K 2) (K.mul c0 (K.mul A A))) (K.mul c1 (K.mul B B)) := by
  have n3 := SU2CharExp.cN_nn K O h1 3
  have n9 := SU2CharExp.cN_nn K O h1 9
  have n2 := SU2CharExp.cN_nn K O h1 2
  have hB0 : O.le K.zero B := O.le_trans _ _ _ (O.mul_nonneg _ _ hc0 hc0) hB
  -- S = 3c₀² + B ≤ 4B
  have hS : O.le (K.add (K.mul (cN K 3) (K.mul c0 c0)) B) (K.mul (cN K 4) B) := by
    have := O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ (cN K 3) hB n3) (O.le_refl B)
    rw [show K.mul (K.mul c0 c0) (cN K 3) = K.mul (cN K 3) (K.mul c0 c0) by lib_ring,
      show K.add (K.mul B (cN K 3)) B = K.mul (cN K 4) B by unfold cN; lib_ring] at this
    exact this
  -- 3c₀A ≤ 4 c₁ B
  have hT : O.le (K.mul (cN K 3) (K.mul c0 A)) (K.mul (cN K 4) (K.mul c1 B)) := by
    have := O.mul_le_mul_right _ _ c1 hS hc1
    rw [K.mul_comm (K.add _ _) c1, show K.mul (K.mul (cN K 4) B) c1 = K.mul (cN K 4) (K.mul c1 B) by lib_ring] at this
    exact O.le_trans _ _ _ hA this
  have hT0 : O.le K.zero (K.mul (cN K 3) (K.mul c0 A)) := O.mul_nonneg _ _ n3 (O.mul_nonneg _ _ hc0 hA0)
  -- 9 c₀² A² ≤ 16 c₁² B²
  have hQ := sq_mono K O _ _ hT0 hT
  -- multiply by 2c₀ and use 32 c₁ ≤ 9 c₀
  have h2c : O.le K.zero (K.mul (cN K 2) c0) := O.mul_nonneg _ _ n2 hc0
  have hQ2 := O.mul_le_mul_right _ _ _ hQ h2c
  have hcb : O.le K.zero (K.mul c0 (K.mul c1 (K.mul B B))) :=
    O.mul_nonneg _ _ hc0 (O.mul_nonneg _ _ hc1 (O.mul_nonneg _ _ hB0 hB0))
  have hE2 := O.mul_le_mul_right _ _ _ hE hcb
  have e1 : K.mul (K.mul (K.mul (cN K 4) (K.mul c1 B)) (K.mul (cN K 4) (K.mul c1 B))) (K.mul (cN K 2) c0)
      = K.mul (K.mul (cN K 32) c1) (K.mul c0 (K.mul c1 (K.mul B B))) := by unfold cN; lib_ring
  rw [e1] at hQ2
  have hF := O.le_trans _ _ _ hQ2 hE2
  -- cancel 9 c₀²
  have e2 : K.mul (K.mul (K.mul (cN K 3) (K.mul c0 A)) (K.mul (cN K 3) (K.mul c0 A))) (K.mul (cN K 2) c0)
      = K.mul (K.mul (cN K 2) (K.mul c0 (K.mul A A))) (K.mul (cN K 9) (K.mul c0 c0)) := by unfold cN; lib_ring
  have e3 : K.mul (K.mul (cN K 9) c0) (K.mul c0 (K.mul c1 (K.mul B B)))
      = K.mul (K.mul c1 (K.mul B B)) (K.mul (cN K 9) (K.mul c0 c0)) := by unfold cN; lib_ring
  rw [e2, e3] at hF
  have n90 : cN K 9 ≠ K.zero := GridQ.cN_pos K O h1 h10 8
  exact O.pos_cancel _ _ _ (O.mul_nonneg _ _ n9 (O.mul_nonneg _ _ hc0 hc0))
    (mul_ne K O _ _ n9 n90 (mul_ne K O _ _ hc0 hc00 hc00)) hF

/-- **link to the ratio bound (G45a ⇒ first hypothesis)**: if 3c₀c_{j+2} ≤ c₁c_{j+1} for all j and c ≥ 0, then
    3c₀ Σ_{j≤M} c_j c_{j+1} ≤ c₁(3c₀² + Σ_{j≤M} c_j²). -/
theorem sum_link (h1 : O.le K.zero K.one) (c : Nat → R) (hc : ∀ j, O.le K.zero (c j))
    (hr : ∀ j, O.le (K.mul (cN K 3) (K.mul (c 0) (c (j + 2)))) (K.mul (c 1) (c (j + 1)))) : ∀ M,
    O.le (K.mul (cN K 3) (K.mul (c 0) (QBinom.sumN K (fun j => K.mul (c j) (c (j + 1))) (M + 1))))
      (K.mul (c 1) (K.add (K.mul (cN K 3) (K.mul (c 0) (c 0))) (QBinom.sumN K (fun j => K.mul (c j) (c j)) (M + 1))))
  | 0 => by
    show O.le (K.mul (cN K 3) (K.mul (c 0) (K.add K.zero (K.mul (c 0) (c 1)))))
      (K.mul (c 1) (K.add (K.mul (cN K 3) (K.mul (c 0) (c 0))) (K.add K.zero (K.mul (c 0) (c 0)))))
    have hz : O.le K.zero (K.mul (c 1) (K.mul (c 0) (c 0))) := O.mul_nonneg _ _ (hc 1) (O.mul_nonneg _ _ (hc 0) (hc 0))
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 3) (K.mul (c 0) (K.mul (c 0) (c 1))))) hz
    rw [show K.add (K.mul (cN K 3) (K.mul (c 0) (K.mul (c 0) (c 1)))) K.zero
        = K.mul (cN K 3) (K.mul (c 0) (K.add K.zero (K.mul (c 0) (c 1)))) by lib_ring,
      show K.add (K.mul (cN K 3) (K.mul (c 0) (K.mul (c 0) (c 1)))) (K.mul (c 1) (K.mul (c 0) (c 0)))
        = K.mul (c 1) (K.add (K.mul (cN K 3) (K.mul (c 0) (c 0))) (K.add K.zero (K.mul (c 0) (c 0)))) by lib_ring] at this
    exact this
  | M + 1 => by
    have ih := sum_link h1 c hc hr M
    have ht := O.mul_le_mul_right _ _ (c (M + 1)) (hr M) (hc (M + 1))
    have := O.add_le_add _ _ _ _ ih ht
    show O.le (K.mul (cN K 3) (K.mul (c 0) (K.add (QBinom.sumN K (fun j => K.mul (c j) (c (j + 1))) (M + 1))
        (K.mul (c (M + 1)) (c (M + 2))))))
      (K.mul (c 1) (K.add (K.mul (cN K 3) (K.mul (c 0) (c 0)))
        (K.add (QBinom.sumN K (fun j => K.mul (c j) (c j)) (M + 1)) (K.mul (c (M + 1)) (c (M + 1))))))
    generalize QBinom.sumN K (fun j => K.mul (c j) (c (j + 1))) (M + 1) = P at this ⊢
    generalize QBinom.sumN K (fun j => K.mul (c j) (c j)) (M + 1) = Sq at this ⊢
    rw [show K.add (K.mul (cN K 3) (K.mul (c 0) P)) (K.mul (K.mul (cN K 3) (K.mul (c 0) (c (M + 2)))) (c (M + 1)))
        = K.mul (cN K 3) (K.mul (c 0) (K.add P (K.mul (c (M + 1)) (c (M + 2))))) by lib_ring,
      show K.add (K.mul (c 1) (K.add (K.mul (cN K 3) (K.mul (c 0) (c 0))) Sq)) (K.mul (K.mul (c 1) (c (M + 1))) (c (M + 1)))
        = K.mul (c 1) (K.add (K.mul (cN K 3) (K.mul (c 0) (c 0))) (K.add Sq (K.mul (c (M + 1)) (c (M + 1))))) by lib_ring] at this
    exact this

end SecondRingAlg

#print axioms SecondRingAlg.second_ring_alg
#print axioms SecondRingAlg.sq_mono
#print axioms SecondRingAlg.mul_ne
#print axioms SecondRingAlg.sum_link
