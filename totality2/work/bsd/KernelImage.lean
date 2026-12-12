/-
  bsd/KernelImage.lean — T39 cycle 50: kernel ⊆ image at E(Q) in the 2-isogeny descent.

  Lean 4 core plus bsd/DualImage (cc) and lib/RingTac. E : y² = x(x² + ax + b), E' : Y² = X(X² − 2aX + c),
  c = a² − 4b. If P = (x, y) ∈ E has x = u² with u ≠ 0, put w = y/u (so w² = u⁴ + au² + b). Then
      X = a + 2u² + 2w,   Y = 2uX
  is a point of E' with Y/(2X) = u, i.e. φ'(X, Y) has x = u² — the explicit preimage.
    preimage_on_curve   w² = u⁴ + au² + b  ⇒  Y² = X(X² − 2aX + c)
  With DualImage (image ⊆ kernel) and DescentHom (α is a homomorphism): exactness at E(Q) in the generic
  case (u ≠ 0, i.e. P ≠ (0,0); the 2-torsion point (0,0) is handled by α(0,0) = b).
-/
import bsd.DualImage

namespace KernelImage
open DetChain LibRing DualImage

variable {R : Type} (K : CRing R)

def T (a b u : R) : R := K.add (K.add (K.mul (K.mul u u) (K.mul u u)) (K.mul a (K.mul u u))) b
def XX (a u w : R) : R := K.add (K.add a (K.add (K.mul u u) (K.mul u u))) (K.add w w)
def YY (a u w : R) : R := K.mul (K.add u u) (XX K a u w)

theorem preimage_on_curve (a b u w : R) (h : K.mul w w = T K a b u) :
    K.mul (YY K a u w) (YY K a u w)
      = K.mul (XX K a u w) (K.add (sub K (K.mul (XX K a u w) (XX K a u w)) (K.mul (K.add a a) (XX K a u w))) (cc K a b)) := by
  have e : K.mul (YY K a u w) (YY K a u w)
      = K.add (K.mul (XX K a u w) (K.add (sub K (K.mul (XX K a u w) (XX K a u w)) (K.mul (K.add a a) (XX K a u w))) (cc K a b)))
          (K.mul (K.neg (K.mul (castN K 4) (XX K a u w))) (sub K (K.mul w w) (T K a b u))) := by
    unfold YY XX T cc; lib_ring
  rw [e, h]
  unfold XX T cc; lib_ring

/-- φ' of the preimage: Y = 2u·X, so Y/(2X) = u and x(φ'(X, Y)) = u². -/
theorem preimage_slope (a u w : R) : YY K a u w = K.mul (K.add u u) (XX K a u w) := rfl

end KernelImage

#print axioms KernelImage.preimage_on_curve
#print axioms KernelImage.preimage_slope
