/-
  ym/Bern2 — T45, MK-dec step N1 (second kink of the reference list): the second-order Bernoulli bound
    bern2   x^n (2 + 2n y + n(n+1) y²) ≤ 2   for x + y = 1, x, y ≥ 0,
  i.e. (1 − y)^(−n) ≥ 1 + n y + n(n+1)/2 y².  The step is x·B_{n+1} = B_n − (n+1)(n+2) y³ with B_n = 2 + 2n y + n(n+1) y².
  Lean 4 core only, no axioms.
-/
import ym.TuranSeg

namespace Bern2

open YMChain LinkIntegral SU2Char UVRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- B_n = 2 + 2n y + n(n+1) y² -/
def B (y : R) (n : Nat) : R :=
  K.add (K.add K.one K.one) (K.add (K.mul (K.add (cN K n) (cN K n)) y) (K.mul (K.mul (cN K n) (K.add (cN K n) K.one)) (K.mul y y)))

theorem bern2 (h1 : O.le K.zero K.one) (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hxy : K.add x y = K.one) :
    ∀ n, O.le (K.mul (pwR K x n) (B K y n)) (K.add K.one K.one)
  | 0 => by
    have e : K.mul (pwR K x 0) (B K y 0) = K.add K.one K.one := by
      show K.mul K.one (K.add (K.add K.one K.one) (K.add (K.mul (K.add (LibRing.castN K 0) (LibRing.castN K 0)) y)
        (K.mul (K.mul (LibRing.castN K 0) (K.add (LibRing.castN K 0) K.one)) (K.mul y y)))) = _
      unfold LibRing.castN
      lib_ring
    rw [e]
    exact O.le_refl _
  | n + 1 => by
    have ih := bern2 h1 x y hx hy hxy n
    have P := AreaLower.pw_nn K O x hx h1 n
    have c := SU2CharExp.cN_nn K O h1 n
    have ex : x = K.add K.one (K.neg y) := by rw [← hxy]; lib_ring
    have e1 : cN K (n + 1) = K.add (cN K n) K.one := by
      unfold SU2Char.cN
      show K.add K.one _ = _
      lib_ring
    refine O.le_trans _ _ _ ?_ ih
    show O.le (K.mul (K.mul (pwR K x n) x) (B K y (n + 1))) (K.mul (pwR K x n) (B K y n))
    unfold B
    rw [e1]
    generalize pwR K x n = Q at P ⊢
    generalize cN K n = C at c ⊢
    have c1 := TMZ.nn_add K O _ _ c h1
    have c2 := TMZ.nn_add K O _ _ c1 h1
    have q := O.mul_nonneg _ _ P (O.mul_nonneg _ _ (O.mul_nonneg _ _ c1 c2) (O.mul_nonneg _ _ hy (O.mul_nonneg _ _ hy hy)))
    rw [ex]
    exact of_cert K O _ _ _ q (by lib_ring)

end Bern2

#print axioms Bern2.bern2
