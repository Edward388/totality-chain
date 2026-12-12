/-
  ym/VPairB — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e6): the theta weight B of a pair is nonnegative.
  With U = Z^n (n = 2M+1) and V = U²·Z² (= Z^{4M+4}), B = 1 − 2U + V:
      one_sub_ge   1 − Z^n ≥ n·(1 − Z)·Z^n                      (0 ≤ Z ≤ 1)
      B_nn         n²·(1 − Z) ≥ 2  ⇒  0 ≤ 1 − 2U + U²Z²
  since B = (1 − U)² − U²(1 − Z)(1 + Z) and (1 − U)² ≥ n²(1 − Z)²U² ≥ 2(1 − Z)U² ≥ (1 + Z)(1 − Z)U².
  In the pair region v = S²(1 − Z) ≥ 3, M ≥ S: n² (1 − Z) ≥ 4S²(1 − Z) ≥ 12.
  Lean 4 core only, no axioms.
-/
import ym.VHPart

namespace VPairB

open YMChain SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem one_sub_ge (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (n : Nat) :
    O.le (K.mul (K.mul (cN K n) (K.add K.one (K.neg Z))) (LibRing.pw K Z n)) (K.add K.one (K.neg (LibRing.pw K Z n))) := by
  rw [VHPart.one_sub_pw K Z n]
  have g : O.le (K.mul (cN K n) (LibRing.pw K Z n)) (VHx0.G K Z n) := VHx0.geo_ge K O h1 Z hZ0 hZ1 0 n
  have w := VHPart.le_sub K O K.one Z hZ1
  have m := O.mul_le_mul_right _ _ _ g w
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ m (R2aAbs.leq K O _ _ (by lib_ring)))

/-- the algebraic core, U = Z^n and c = n as atoms -/
theorem core (U c Z : R) (hZ1 : O.le Z K.one) (U0 : O.le K.zero U) (c0 : O.le K.zero c)
    (og : O.le (K.mul (K.mul c (K.add K.one (K.neg Z))) U) (K.add K.one (K.neg U)))
    (hn : O.le (K.add K.one K.one) (K.mul (K.mul c c) (K.add K.one (K.neg Z)))) :
    O.le K.zero (K.add (K.add K.one (K.neg (K.add U U))) (K.mul (K.mul U U) (K.mul Z Z))) := by
  have w0 := VHPart.le_sub K O K.one Z hZ1
  have x0 : O.le K.zero (K.mul (K.mul c (K.add K.one (K.neg Z))) U) := O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 w0) U0
  have sq1 := O.mul_le_mul_right _ _ _ og x0
  have sq2 := O.mul_le_mul_right _ _ (K.add K.one (K.neg U)) og (O.le_trans _ _ _ x0 og)
  have sq : O.le (K.mul (K.mul (K.mul c (K.add K.one (K.neg Z))) U) (K.mul (K.mul c (K.add K.one (K.neg Z))) U))
      (K.mul (K.add K.one (K.neg U)) (K.add K.one (K.neg U))) :=
    O.le_trans _ _ _ sq1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ sq2 (R2aAbs.leq K O _ _ (by lib_ring))))
  have wU := O.mul_nonneg _ _ w0 (O.mul_nonneg _ _ U0 U0)
  have t1 := O.mul_le_mul_right _ _ (K.mul (K.add K.one (K.neg Z)) (K.mul U U)) hn wU
  have z2 : O.le (K.add K.one Z) (K.add K.one K.one) := O.add_le_add _ _ _ _ (O.le_refl _) hZ1
  have t2 := O.mul_le_mul_right _ _ (K.mul (K.add K.one (K.neg Z)) (K.mul U U)) z2 wU
  have s := O.le_trans _ _ _ t2 (O.le_trans _ _ _ t1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) sq))
  have d := VHPart.le_sub K O _ _ s
  exact O.le_trans _ _ _ d (R2aAbs.leq K O _ _ (by lib_ring))

/-- **B ≥ 0** -/
theorem B_nn (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (n : Nat)
    (hn : O.le (K.add K.one K.one) (K.mul (cN K (n * n)) (K.add K.one (K.neg Z)))) :
    O.le K.zero (K.add (K.add K.one (K.neg (K.add (LibRing.pw K Z n) (LibRing.pw K Z n))))
      (K.mul (K.mul (LibRing.pw K Z n) (LibRing.pw K Z n)) (K.mul Z Z))) := by
  rw [SU2CharExp.cN_mul K n n] at hn
  exact core K O (LibRing.pw K Z n) (cN K n) Z hZ1 (VHx0.pw_unit K O h1 Z hZ0 hZ1 n).1 (SU2CharExp.cN_nn K O h1 n)
    (one_sub_ge K O h1 Z hZ0 hZ1 n) hn

end VPairB

#print axioms VPairB.one_sub_ge
#print axioms VPairB.core
#print axioms VPairB.B_nn
