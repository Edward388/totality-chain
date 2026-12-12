/-
  ym/R2aVab — T45, G56e-4b5 [T1] (R2a-4): the range of v = 1 − q^{2m} (q = 1 − x) in homogeneous form, for
  τ = m·u with 3 ≤ τ, 3τ ≤ 10, 0 ≤ u, 0 ≤ x ≤ 1:
      va   0 ≤ 9u²v − 54xu + 200x²            (v ≥ a = ξu(6 − (200/9)ξu), ξ = x/u²)
      vb   0 ≤ 2000xu + 3u⁴ − 300u²v           (v ≤ b = (20/3)ξu + u²/100)
  Lean 4 core only, no axioms.
-/
import ym.R2aV
import ym.R2aT6

namespace R2aVab

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 0 ≤ 2·T ⇒ 0 ≤ T -/
theorem half_nn (T : R) (h : O.le K.zero (K.mul (K.add K.one K.one) T)) : O.le K.zero T := by
  rcases O.le_total K.zero T with p | p
  · exact p
  · have s := O.add_le_add _ _ _ _ (O.le_refl T) p
    have t : O.le (K.mul (K.add K.one K.one) T) T :=
      O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))
    exact O.le_trans _ _ _ h t

theorem va (h1 : O.le K.zero K.one) (u x : R) (m : Nat) (hu0 : O.le K.zero u) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (ht3 : O.le (cN K 3) (K.mul (cN K m) u)) (ht4 : O.le (K.mul (cN K 3) (K.mul (cN K m) u)) (cN K 10)) :
    O.le K.zero (K.add (K.add (K.mul (cN K 9) (K.mul (K.mul u u) (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * m))))))
      (K.neg (K.mul (cN K 54) (K.mul x u)))) (K.mul (cN K 200) (K.mul x x))) := by
  have b2 := R2aV.bin2 K O h1 x hx0 hx1 (2 * m)
  unfold R2aV.rhs at b2
  rw [SU2CharExp.cN_mul K 2 m] at b2
  generalize pwR K (K.add K.one (K.neg x)) (2 * m) = Q at b2 ⊢
  -- 9u²(1 − Q)·2 ≥ 9u²(4mx − 2m(2m−1)x²);  with τ = m u
  have hu2 : O.le K.zero (K.mul u u) := O.mul_nonneg _ _ hu0 hu0
  have s1 := O.mul_le_mul_right _ _ (K.mul (cN K 9) (K.mul u u)) b2 (O.mul_nonneg _ _ (BDom.cnn K O h1 9) hu2)
  -- the slack: 2·(…) − (b2 consequence) = 18xu(τ − 3) + 2x²(200 − 18τ²) + 18 m x² u²  ≥ 0
  have hτ0 : O.le K.zero (K.add (K.mul (cN K m) u) (K.neg (cN K 3))) := BDom.subNN K O _ _ ht3
  have hτ1 : O.le K.zero (K.add (cN K 10) (K.neg (K.mul (cN K 3) (K.mul (cN K m) u)))) := BDom.subNN K O _ _ ht4
  have hτp : O.le K.zero (K.mul (cN K m) u) := O.le_trans _ _ _ (BDom.cnn K O h1 3) ht3
  have hτs : O.le K.zero (K.add (cN K 10) (K.mul (cN K 3) (K.mul (cN K m) u))) :=
    R2aHelp.addnn K O _ _ (BDom.cnn K O h1 10) (O.mul_nonneg _ _ (BDom.cnn K O h1 3) hτp)
  have k1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 36) (O.mul_nonneg _ _ hx0 hu0)) hτ0
  have k2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 4) (O.mul_nonneg _ _ hx0 hx0)) (O.mul_nonneg _ _ hτ1 hτs)
  have k3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 18) (BDom.cnn K O h1 m))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx0 hx0) hu2)
  have s := O.add_le_add _ _ _ _ s1 (R2aHelp.addnn K O _ _ (R2aHelp.addnn K O _ _ k1 k2) k3)
  -- s : (2Q)·9u² + 0 ≤ rhs·9u² + slack ;  rearranged: 0 ≤ 2·(target)
  have t := O.add_le_add _ _ _ _ s (O.le_refl (K.neg (K.mul (K.mul (K.add K.one K.one) Q) (K.mul (cN K 9) (K.mul u u)))))
  have t2 : O.le K.zero (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (cN K 9) (K.mul (K.mul u u) (K.add K.one (K.neg Q))))
      (K.neg (K.mul (cN K 54) (K.mul x u)))) (K.mul (cN K 200) (K.mul x x)))) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by
      generalize cN K m = M
      unfold SU2Char.cN
      ring_z)))
  exact half_nn K O _ t2

theorem vb (h1 : O.le K.zero K.one) (u x : R) (m : Nat) (hu0 : O.le K.zero u) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (ht4 : O.le (K.mul (cN K 3) (K.mul (cN K m) u)) (cN K 10)) :
    O.le K.zero (K.add (K.add (K.mul (cN K 2000) (K.mul x u)) (K.mul (cN K 3) (K.mul (K.mul u u) (K.mul u u))))
      (K.neg (K.mul (cN K 300) (K.mul (K.mul u u) (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * m)))))))) := by
  have b := R2aV.vup K O h1 x hx0 hx1 (2 * m)
  rw [SU2CharExp.cN_mul K 2 m] at b
  generalize pwR K (K.add K.one (K.neg x)) (2 * m) = Q at b ⊢
  have hu2 : O.le K.zero (K.mul u u) := O.mul_nonneg _ _ hu0 hu0
  have s1 := O.mul_le_mul_right _ _ (K.mul (cN K 300) (K.mul u u)) b (O.mul_nonneg _ _ (BDom.cnn K O h1 300) hu2)
  have hτ1 : O.le K.zero (K.add (cN K 10) (K.neg (K.mul (cN K 3) (K.mul (cN K m) u)))) := BDom.subNN K O _ _ ht4
  have k1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 200) (O.mul_nonneg _ _ hx0 hu0)) hτ1
  have k2 := O.mul_nonneg _ _ (BDom.cnn K O h1 3) (O.mul_nonneg _ _ hu2 hu2)
  have s := O.add_le_add _ _ _ _ s1 (R2aHelp.addnn K O _ _ k1 k2)
  have t := O.add_le_add _ _ _ _ s (O.le_refl (K.neg (K.mul (K.add K.one (K.neg Q)) (K.mul (cN K 300) (K.mul u u)))))
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by
    generalize cN K m = M
    unfold SU2Char.cN
    ring_z)))

end R2aVab

#print axioms R2aVab.half_nn
#print axioms R2aVab.va
#print axioms R2aVab.vb
