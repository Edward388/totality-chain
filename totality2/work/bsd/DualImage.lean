/-
  bsd/DualImage.lean — T39 cycle 47: image ⊆ kernel in the 2-isogeny descent.

  Lean 4 core plus lib/RingTac (shared normaliser). E : y² = x(x² + ax + b), the isogenous
  E' : Y² = X(X² − 2aX + c) with c = a² − 4b, and the dual isogeny φ' : E' → E,
      (X, Y) ↦ (x, y) = (Y²/(2X)², Y(c − X²)/(2X)³ · X)  (weighted form: x = x'/z², y = y'/z³, z = 2X).
    core_identity   Y² = X(X² − 2aX + c)  ⇒  X²(c − X²)² = Y⁴ + 4aY²X² + 16bX⁴
    dual_on_curve   the weighted point (x', y', z) = (Y², Y(c − X²)X, 2X) satisfies
                    y'² = x'³ + a x'² z² + b x' z⁴
  Since x' = Y² is a square, x(φ'(Q)) = (Y/2X)² is a square: α ∘ φ' = 1, i.e. image(φ') ⊆ ker(α) — the
  first half of exactness at E(Q) in the descent sequence (with DescentHom: α is a homomorphism).
-/
import lib.RingTac

namespace DualImage
open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- c = a² − 4b. -/
def cc (a b : R) : R := sub K (K.mul a a) (K.mul (castN K 4) b)

theorem core_identity (a b X Y : R)
    (h : K.mul Y Y = K.mul X (K.add (sub K (K.mul X X) (K.mul (K.add a a) X)) (cc K a b))) :
    K.mul (K.mul (K.mul X X) (sub K (cc K a b) (K.mul X X))) (sub K (cc K a b) (K.mul X X))
      = K.add (K.add (K.mul (K.mul Y Y) (K.mul Y Y)) (K.mul (K.mul (castN K 4) a) (K.mul (K.mul Y Y) (K.mul X X))))
          (K.mul (K.mul (castN K 16) b) (K.mul (K.mul X X) (K.mul X X))) := by
  rw [h]; unfold cc; lib_ring

/-- **The dual isogeny lands on E, with a square x-numerator.** -/
theorem dual_on_curve (a b X Y : R)
    (h : K.mul Y Y = K.mul X (K.add (sub K (K.mul X X) (K.mul (K.add a a) X)) (cc K a b))) :
    K.mul (K.mul (K.mul Y (sub K (cc K a b) (K.mul X X))) X) (K.mul (K.mul Y (sub K (cc K a b) (K.mul X X))) X)
      = K.add (K.add (K.mul (K.mul (K.mul Y Y) (K.mul Y Y)) (K.mul Y Y))
          (K.mul (K.mul a (K.mul (K.mul Y Y) (K.mul Y Y))) (K.mul (K.add X X) (K.add X X))))
          (K.mul (K.mul b (K.mul Y Y)) (K.mul (K.mul (K.add X X) (K.add X X)) (K.mul (K.add X X) (K.add X X)))) := by
  have e : K.mul (K.mul (K.mul Y (sub K (cc K a b) (K.mul X X))) X) (K.mul (K.mul Y (sub K (cc K a b) (K.mul X X))) X)
      = K.mul (K.mul Y Y) (K.mul (K.mul (K.mul X X) (sub K (cc K a b) (K.mul X X))) (sub K (cc K a b) (K.mul X X))) := by
    lib_ring
  rw [e, core_identity K a b X Y h]
  lib_ring

end DualImage

#print axioms DualImage.core_identity
#print axioms DualImage.dual_on_curve
