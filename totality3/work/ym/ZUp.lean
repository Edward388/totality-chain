/-
  ym/ZUp — T45, G56e-4b5 [T1] (R2a): the upper bound of a power (1 − a)^N by the truncated binomial T₆ (BinLow):
      sub_add_le   0 ≤ a ≤ 1  ⇒  (1 − a)^N·(1 + a)^N ≤ 1
      zup          0 ≤ a ≤ 1  ⇒  (1 − a)^N·T₆(N, a) ≤ 720
  Lean 4 core only, no axioms.
-/
import ym.BinLow

namespace ZUp

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_mul2 (x y : R) : ∀ N, pwR K (K.mul x y) N = K.mul (pwR K x N) (pwR K y N)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | N + 1 => by
    show K.mul (pwR K (K.mul x y) N) (K.mul x y) = K.mul (K.mul (pwR K x N) x) (K.mul (pwR K y N) y)
    rw [pw_mul2 x y N]
    generalize pwR K x N = A
    generalize pwR K y N = B
    lib_ring

theorem sub_add_le (h1 : O.le K.zero K.one) (a : R) (ha0 : O.le K.zero a) (ha1 : O.le a K.one) (N : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg a)) N) (pwR K (K.add K.one a) N)) K.one := by
  rw [← pw_mul2 K]
  have haa : O.le (K.mul a a) K.one := by
    have t := O.mul_le_mul_right _ _ _ ha1 ha0
    exact O.le_trans _ _ _ t (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) ha1)
  have p0 : O.le K.zero (K.mul (K.add K.one (K.neg a)) (K.add K.one a)) :=
    O.le_trans _ _ _ (BDom.subNN K O _ _ haa) (N0Close.le_eq K O _ _ (by lib_ring))
  have p1 : O.le (K.mul (K.add K.one (K.neg a)) (K.add K.one a)) K.one := by
    have t := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg (K.mul a a)))) (O.mul_nonneg _ _ ha0 ha0)
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring)))
  exact BDom.pwL K O _ p0 p1 N

theorem zup (h1 : O.le K.zero K.one) (a : R) (ha0 : O.le K.zero a) (ha1 : O.le a K.one) (N : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg a)) N) (BinLow.T6 K (cN K N) a)) (cN K 720) := by
  have hp := NegBin.pw_nn K O _ (BDom.subNN K O _ _ ha1) h1 N
  have t := O.mul_le_mul_right _ _ _ (BinLow.low K O h1 a ha0 N) hp
  have s := sub_add_le K O h1 a ha0 ha1 N
  have u := O.mul_le_mul_right _ _ _ s (BDom.cnn K O h1 720)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ u (N0Close.le_eq K O _ _ ?_))))
  · lib_ring
  · generalize pwR K (K.add K.one (K.neg a)) N = P
    generalize pwR K (K.add K.one a) N = Q
    lib_ring
  · lib_ring

end ZUp

#print axioms ZUp.pw_mul2
#print axioms ZUp.sub_add_le
#print axioms ZUp.zup
