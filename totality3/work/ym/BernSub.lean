/-
  ym/BernSub — T45, G56e-4b5 [T1] (R2a): the Bernoulli upper bound for 1 − q^a used in the Boole remainder
  (Y_i = 1 − q^{2S+2i} ≤ (2S+2i)·x, x = 1 − q):
      one_sub_pw   0 ≤ q ≤ 1  ⇒  1 − q^a ≤ a·(1 − q)
  Lean 4 core only, no axioms.
-/
import ym.BDom

namespace BernSub

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem one_sub_pw (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) :
    ∀ a, O.le (K.add K.one (K.neg (pwR K q a))) (K.mul (cN K a) (K.add K.one (K.neg q)))
  | 0 => by
    show O.le (K.add K.one (K.neg K.one)) (K.mul K.zero (K.add K.one (K.neg q)))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | a + 1 => by
    have ih := one_sub_pw q hq0 hq1 a
    have hp := BDom.pwL K O q hq0 hq1 a
    have hx := BDom.subNN K O _ _ hq1
    have t := O.mul_le_mul_right _ _ _ hp hx
    have s := O.add_le_add _ _ _ _ ih t
    show O.le (K.add K.one (K.neg (K.mul (pwR K q a) q))) (K.mul (K.add K.one (cN K a)) (K.add K.one (K.neg q)))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · generalize pwR K q a = P
      lib_ring
    · generalize cN K a = c
      lib_ring

end BernSub

#print axioms BernSub.one_sub_pw
