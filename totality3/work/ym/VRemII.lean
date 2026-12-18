/-
  ym/VRemII — T45, W-pos, pair route, step e10, region IIb: the coefficients of the pair tail with their signs, for
  U = Z^(2M+1) with 10·U ≤ 7, 0 ≤ 100·x ≤ 1, Z = 1 − x and M = a + xo ≥ 1:
    b_nn      0 ≤ B = 1 − 2U + U²Z²
    k_nn      0 ≤ 4M·U(1 − UZ²) + 2U(1 − 2UZ²)
    p0_sgn    |p₀| ≤ (xo² + 2a·xo)·B + (4M·U(1 − UZ²) + 2U(1 − 2UZ²))
    rem_c     R_d ≥ 0 bounds with 1000·R_d ≤ C_d  ⇒  1000·(P₀R₀ + (2aB·R₁ + B·R₂)) ≤ C₀P₀ + (C₁·2aB + C₂B)
  (the exact absolute values replace the crude bounds of ym/VRemP used on region I).  Lean 4 core only, no axioms.
-/
import ym.VRemP
import ym.RingZ

namespace VRemII

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 0 ≤ 1 − 2U + U²Z² -/
theorem b_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (U x : R) (u0 : O.le K.zero U) (u1 : O.le U K.one)
    (hu : O.le (K.mul (cN K 10) U) (cN K 7)) (x0 : O.le K.zero x) (x1 : O.le (K.mul (cN K 100) x) K.one) :
    O.le K.zero (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))))) := by
  have p := VHPart.le_sub K O _ _ hu
  have uu0 := O.mul_nonneg _ _ u0 u0
  have uu1 : O.le (K.mul U U) K.one := O.le_trans _ _ _ (VRemP.mul_le_r K O U U u1 u0) u1
  have y0 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 100) x0
  have q := VHPart.le_sub K O _ _ (O.le_trans _ _ _ (VRemP.mul_le_r K O (K.mul U U) (K.mul (cN K 100) x) uu1 y0) x1)
  have c2 := B2Box.cN_nn K O h1 2
  have c6 := B2Box.cN_nn K O h1 6
  have s := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 7) (O.mul_nonneg _ _ c6 p))
    (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ p p) (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ c2 q)
      (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 100) (O.mul_nonneg _ _ uu0 (O.mul_nonneg _ _ x0 x0)))))
  refine B2Box.nn_cancel K O (cN K 100) _ (B2Box.pos_succ K O h1 h10 99) ?_
  have e : K.add (K.add (cN K 7) (K.mul (cN K 6) (K.add (cN K 7) (K.neg (K.mul (cN K 10) U)))))
      (K.add (K.mul (K.add (cN K 7) (K.neg (K.mul (cN K 10) U))) (K.add (cN K 7) (K.neg (K.mul (cN K 10) U))))
        (K.add (K.mul (cN K 2) (K.add K.one (K.neg (K.mul (K.mul U U) (K.mul (cN K 100) x)))))
          (K.mul (cN K 100) (K.mul (K.mul U U) (K.mul x x))))) =
      K.mul (cN K 100) (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))))) := by
    unfold VPairTheta2.cB SU2Char.cN
    ring_z
  rw [e] at s
  exact s

/-- 0 ≤ 4M·U(1 − UZ²) + 2U(1 − 2UZ²) for M ≥ 1 -/
theorem k_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (U Z M : R) (u0 : O.le K.zero U)
    (hu : O.le (K.mul (cN K 10) U) (cN K 7)) (z0 : O.le K.zero Z) (z1 : O.le Z K.one) (hM : O.le K.one M) :
    O.le K.zero (K.add (VRemP.mid K U Z M) (VRemP.lst K U Z)) := by
  have M0 := O.le_trans _ _ _ h1 hM
  have m1 := VHPart.le_sub K O _ _ hM
  have zz0 := O.mul_nonneg _ _ z0 z0
  have zz1 : O.le (K.mul Z Z) K.one := O.le_trans _ _ _ (VRemP.mul_le_r K O Z Z z1 z0) z1
  have v0 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) u0
  have g : O.le (K.mul (K.mul Z Z) (K.mul (cN K 10) U)) (cN K 7) := O.le_trans _ _ _ (VRemP.mul_le_r K O _ _ zz1 v0) hu
  have p := VHPart.le_sub K O _ _ g
  have mm := HeatGoodL.add_nn K O _ _ M0 h1
  have s := O.mul_nonneg _ _ u0 (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (O.mul_nonneg _ _ p mm))
    (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 12) m1) (B2Box.cN_nn K O h1 4)))
  refine B2Box.nn_cancel K O (cN K 10) _ (B2Box.pos_succ K O h1 h10 9) ?_
  have e : K.mul U (K.add (K.mul (cN K 4) (K.mul (K.add (cN K 7) (K.neg (K.mul (K.mul Z Z) (K.mul (cN K 10) U)))) (K.add M K.one)))
        (K.add (K.mul (cN K 12) (K.add M (K.neg K.one))) (cN K 4))) =
      K.mul (cN K 10) (K.add (VRemP.mid K U Z M) (VRemP.lst K U Z)) := by
    unfold VRemP.mid VRemP.lst SU2Char.cN
    ring_z
  rw [e] at s
  exact s

/-- the exact bound of |p₀| -/
def P0 (U Z : R) (a xo : Nat) : R :=
  K.add (K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.mul (K.mul (cN K 2) (cN K a)) (cN K xo)))
      (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z))))
    (K.add (VRemP.mid K U Z (cN K (a + xo))) (VRemP.lst K U Z))

theorem p0_sgn (h1 : O.le K.zero K.one) (U Z : R) (a xo : Nat)
    (hB : O.le K.zero (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z))))
    (hk : O.le K.zero (K.add (VRemP.mid K U Z (cN K (a + xo))) (VRemP.lst K U Z))) :
    VRemP.Ab K O (P0 K U Z a xo) (K.add (VPairTheta2.cA K U (K.mul (K.mul U U) (K.mul Z Z)) (a + xo))
        (K.neg (K.mul (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z))) (K.mul (cN K a) (cN K a))))) := by
  rw [VRemP.p0_eq]
  have nx := B2Box.cN_nn K O h1 xo
  have c0 := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ nx nx)
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 a)) nx)
  exact VPairRem.add_abs K O _ _ _ _ (VRemP.ab_nn K O _ _ (O.mul_nonneg _ _ c0 hB) (O.le_refl _))
    (VRemP.ab_neg K O _ _ (VRemP.ab_nn K O _ _ hk (O.le_refl _)))

/-- constants for the three sums -/
theorem rem_c (h1 : O.le K.zero K.one) (C0 C1 C2 : Nat) (p q s r0 r1 r2 : R) (hp : O.le K.zero p) (hq : O.le K.zero q) (hs : O.le K.zero s)
    (a0 : O.le (K.mul (cN K 1000) r0) (cN K C0)) (a1 : O.le (K.mul (cN K 1000) r1) (cN K C1)) (a2 : O.le (K.mul (cN K 1000) r2) (cN K C2)) :
    O.le (K.mul (cN K 1000) (K.add (K.mul p r0) (K.add (K.mul q r1) (K.mul s r2))))
      (K.add (K.mul (cN K C0) p) (K.add (K.mul (cN K C1) q) (K.mul (cN K C2) s))) := by
  have t := O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ p a0 hp)
    (O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ q a1 hq) (O.mul_le_mul_right _ _ s a2 hs))
  generalize cN K 1000 = n at t ⊢
  have e : K.add (K.mul (K.mul n r0) p) (K.add (K.mul (K.mul n r1) q) (K.mul (K.mul n r2) s)) =
      K.mul n (K.add (K.mul p r0) (K.add (K.mul q r1) (K.mul s r2))) := by lib_ring
  rw [e] at t
  exact t

end VRemII

#print axioms VRemII.b_nn
#print axioms VRemII.k_nn
#print axioms VRemII.p0_sgn
#print axioms VRemII.rem_c
