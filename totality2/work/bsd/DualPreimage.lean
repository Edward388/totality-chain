/-
  bsd/DualPreimage.lean — T39 cycle 54: the preimage is exact as a point (both coordinates).

  Lean 4 core plus bsd/KernelImage (T, XX, YY) and lib/RingTac. φ'(X, Y) = (Y²/(2X)², Y(c − X²)/(8X²)).
  For w² = T = u⁴ + au² + b, X = a + 2u² + 2w, Y = 2uX:
    y_numerator    Y(c − X²) = (−uw)·8X²            so φ'(X, Y) = (u², −uw)
    exact_point    with w := −w' (w'² = T, y = uw'):  φ'(X, Y) = (u², uw') = P
  (computed first on y² = x³ + 3x and y² = x³ + x² + 2x: the sign choice X = a + 2u² − 2w' is the one
  mapping to P, the other to −P). Together with KernelImage: P = φ'(Q) exactly, so ker α = im φ'
  at E(Q) for P ≠ (0,0) with x(P) a nonzero square.
-/
import bsd.KernelImage

namespace DualPreimage
open DetChain LibRing DualImage KernelImage

variable {R : Type} (K : CRing R)

theorem y_numerator (a b u w : R) (h : K.mul w w = T K a b u) :
    K.mul (YY K a u w) (sub K (cc K a b) (K.mul (XX K a u w) (XX K a u w)))
      = K.mul (K.neg (K.mul u w)) (K.mul (castN K 8) (K.mul (XX K a u w) (XX K a u w))) := by
  have e : K.mul (YY K a u w) (sub K (cc K a b) (K.mul (XX K a u w) (XX K a u w)))
      = K.add (K.mul (K.neg (K.mul u w)) (K.mul (castN K 8) (K.mul (XX K a u w) (XX K a u w))))
          (K.mul (K.mul (castN K 8) (K.mul u (XX K a u w))) (sub K (K.mul w w) (KernelImage.T K a b u))) := by
    unfold YY XX KernelImage.T cc; lib_ring
  rw [e, h]
  unfold XX KernelImage.T; lib_ring

/-- **φ'(Q) = P exactly**: with the sign X = a + 2u² − 2w', the y-numerator is (uw')·8X². -/
theorem exact_point (a b u w' : R) (h : K.mul w' w' = T K a b u) :
    K.mul (YY K a u (K.neg w')) (sub K (cc K a b) (K.mul (XX K a u (K.neg w')) (XX K a u (K.neg w'))))
      = K.mul (K.mul u w') (K.mul (castN K 8) (K.mul (XX K a u (K.neg w')) (XX K a u (K.neg w')))) := by
  have h' : K.mul (K.neg w') (K.neg w') = T K a b u := by
    rw [← h]; lib_ring
  rw [y_numerator K a b u (K.neg w') h']
  lib_ring

end DualPreimage

#print axioms DualPreimage.y_numerator
#print axioms DualPreimage.exact_point
