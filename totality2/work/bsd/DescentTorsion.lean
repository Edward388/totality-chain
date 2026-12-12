/-
  bsd/DescentTorsion.lean — T39 cycle 52: the descent map at the 2-torsion point (0, 0).

  Lean 4 core plus lib/Vieta3 (vieta2). On y² = x(x² + ax + b), α(0,0) := b mod squares. A line through
  (0,0) is y = λx; its two further intersection points have x ≠ 0 and are roots of t² + (a − λ²)t + b:
    line_root     x ≠ 0, (λx)² = x³ + ax² + bx  ⇒  quad(a − λ², b)(x) = 0     (integral domain)
    torsion_hom   two distinct such x₂, x₃:  x₂ x₃ = b
  so α(0,0)·α(P₂)·α(P₃) = b·b, a square: the homomorphism property including the torsion point.
  With DescentHom (generic collinear triples) α is a homomorphism on every collinear triple with
  distinct x-coordinates.
-/
import lib.Vieta3

namespace DescentTorsion
open DetChain LibRing LibVieta

variable {R : Type} (K : CRing R)

theorem line_root (hK : NoZD K) (a b lam x : R) (hx : x ≠ K.zero)
    (h : K.mul (K.mul lam x) (K.mul lam x) = K.add (K.add (pw K x 3) (K.mul a (pw K x 2))) (K.mul b x)) :
    quad K (sub K a (K.mul lam lam)) b x = K.zero := by
  have e : K.mul x (quad K (sub K a (K.mul lam lam)) b x)
      = sub K (K.add (K.add (pw K x 3) (K.mul a (pw K x 2))) (K.mul b x)) (K.mul (K.mul lam x) (K.mul lam x)) := by
    unfold quad; lib_ring
  rw [h] at e
  have z : sub K (K.add (K.add (pw K x 3) (K.mul a (pw K x 2))) (K.mul b x))
      (K.add (K.add (pw K x 3) (K.mul a (pw K x 2))) (K.mul b x)) = K.zero := by lib_ring
  exact cancel_left K hK _ _ hx (e.trans z)

/-- **Torsion case of the homomorphism property**: x₂x₃ = b. -/
theorem torsion_hom (hK : NoZD K) (a b lam x2 x3 : R) (h2 : x2 ≠ K.zero) (h3 : x3 ≠ K.zero) (h23 : x2 ≠ x3)
    (p2 : K.mul (K.mul lam x2) (K.mul lam x2) = K.add (K.add (pw K x2 3) (K.mul a (pw K x2 2))) (K.mul b x2))
    (p3 : K.mul (K.mul lam x3) (K.mul lam x3) = K.add (K.add (pw K x3 3) (K.mul a (pw K x3 2))) (K.mul b x3)) :
    K.mul x2 x3 = b :=
  ((vieta2 K hK _ b x2 x3 h23 (line_root K hK a b lam x2 h2 p2) (line_root K hK a b lam x3 h3 p3)).2).symm

end DescentTorsion

#print axioms DescentTorsion.line_root
#print axioms DescentTorsion.torsion_hom
