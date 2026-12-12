/-
  ym/R2aV — T45, G56e-4b5 [T1] (R2a-4): two-sided bounds for v = 1 − q^N, q = 1 − x, 0 ≤ x ≤ 1:
      cc_nn   0 ≤ N(N − 1)
      bin2    2·q^N ≤ 2 − 2N·x + N(N − 1)·x²        (so 2v ≥ 2Nx − N(N−1)x²)
      vup     1 − q^N ≤ N·x                          (BernSub.one_sub_pw)
  Lean 4 core only, no axioms.
-/
import ym.R2aHelp

namespace R2aV

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cc_nn (h1 : O.le K.zero K.one) : ∀ N, O.le K.zero (K.mul (cN K N) (K.add (cN K N) (K.neg K.one)))
  | 0 => N0Close.le_eq K O _ _ (by show K.zero = K.mul K.zero (K.add K.zero (K.neg K.one)); lib_ring)
  | N + 1 => by
    have hc := BDom.cnn K O h1 N
    have hc1 := BDom.cnn K O h1 (N + 1)
    have t := O.mul_nonneg _ _ hc1 hc
    refine O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)
    show K.mul (K.add K.one (cN K N)) (cN K N) = K.mul (K.add K.one (cN K N)) (K.add (K.add K.one (cN K N)) (K.neg K.one))
    lib_ring

/-- 2 − 2N·x + N(N − 1)·x² -/
def rhs (x : R) (N : Nat) : R :=
  K.add (K.add (K.add K.one K.one) (K.neg (K.mul (K.add K.one K.one) (K.mul (cN K N) x))))
    (K.mul (K.mul (cN K N) (K.add (cN K N) (K.neg K.one))) (K.mul x x))

theorem bin2 (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : ∀ N,
    O.le (K.mul (K.add K.one K.one) (pwR K (K.add K.one (K.neg x)) N)) (rhs K x N)
  | 0 => N0Close.le_eq K O _ _ (by
    unfold rhs
    show K.mul (K.add K.one K.one) K.one = K.add (K.add (K.add K.one K.one) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero x))))
      (K.mul (K.mul K.zero (K.add K.zero (K.neg K.one))) (K.mul x x))
    lib_ring)
  | N + 1 => by
    have ih := bin2 h1 x hx0 hx1 N
    have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
    have t := O.mul_le_mul_right _ _ _ ih hq0
    have c := cc_nn K O h1 N
    have x3 := O.mul_nonneg _ _ c (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx0 hx0) hx0)
    show O.le (K.mul (K.add K.one K.one) (K.mul (pwR K (K.add K.one (K.neg x)) N) (K.add K.one (K.neg x)))) (rhs K x (N + 1))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t ?_)
    · lib_ring
    · have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (rhs K x N) (K.add K.one (K.neg x)))) x3
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
      · lib_ring
      · unfold rhs
        show _ = K.add (K.add (K.add K.one K.one) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add K.one (cN K N)) x))))
          (K.mul (K.mul (K.add K.one (cN K N)) (K.add (K.add K.one (cN K N)) (K.neg K.one))) (K.mul x x))
        generalize cN K N = c
        lib_ring

theorem vup (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat) :
    O.le (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) N))) (K.mul (cN K N) x) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
  have hq1 : O.le (K.add K.one (K.neg x)) K.one := by
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg x))) hx0
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))
  have t := BernSub.one_sub_pw K O _ hq0 hq1 N
  exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))

end R2aV

#print axioms R2aV.cc_nn
#print axioms R2aV.bin2
#print axioms R2aV.vup
