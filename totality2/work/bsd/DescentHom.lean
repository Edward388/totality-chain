/-
  bsd/DescentHom.lean — T39 cycle 44: the homomorphism property of the descent map, collinear form.

  Lean 4 core plus lib/Vieta3 (shared library: vieta3, lib_ring). For the curve y² = x³ + a x² + b x over
  an integral domain, three points with distinct x-coordinates on one line y = λx + ν have
      x₁ x₂ x₃ = ν²,
  i.e. the map P ↦ x(P) mod squares sends P + Q + R = O (collinear points) to 1: α is a homomorphism
  (on points with x ≠ 0 and distinct x, the generic case of the descent exact sequence; Silverman
  AEC X.4.9 cites exactly this computation).
    on_line_root   (λx+ν)² = x³ + a x² + b x  ⇔  x is a root of t³ + (a−λ²)t² + (b−2λν)t − ν²
    collinear_square   x₁x₂x₃ = ν²
-/
import lib.Vieta3

namespace DescentHom
open DetChain LibRing LibVieta

variable {R : Type} (K : CRing R)

theorem on_line_root (a b lam nu x : R)
    (h : K.mul (K.add (K.mul lam x) nu) (K.add (K.mul lam x) nu)
      = K.add (K.add (pw K x 3) (K.mul a (pw K x 2))) (K.mul b x)) :
    cubic K (sub K a (K.mul lam lam)) (sub K b (K.mul (K.add lam lam) nu)) (K.neg (K.mul nu nu)) x = K.zero := by
  have e : cubic K (sub K a (K.mul lam lam)) (sub K b (K.mul (K.add lam lam) nu)) (K.neg (K.mul nu nu)) x
      = sub K (K.add (K.add (pw K x 3) (K.mul a (pw K x 2))) (K.mul b x))
          (K.mul (K.add (K.mul lam x) nu) (K.add (K.mul lam x) nu)) := by
    unfold cubic; lib_ring
  rw [e, h]
  have z : sub K (K.add (K.add (pw K x 3) (K.mul a (pw K x 2))) (K.mul b x))
      (K.add (K.add (pw K x 3) (K.mul a (pw K x 2))) (K.mul b x)) = K.zero := by lib_ring
  exact z

/-- **Collinear points have x₁x₂x₃ = ν².** -/
theorem collinear_square (hK : NoZD K) (a b lam nu x1 x2 x3 : R)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (p1 : K.mul (K.add (K.mul lam x1) nu) (K.add (K.mul lam x1) nu)
      = K.add (K.add (pw K x1 3) (K.mul a (pw K x1 2))) (K.mul b x1))
    (p2 : K.mul (K.add (K.mul lam x2) nu) (K.add (K.mul lam x2) nu)
      = K.add (K.add (pw K x2 3) (K.mul a (pw K x2 2))) (K.mul b x2))
    (p3 : K.mul (K.add (K.mul lam x3) nu) (K.add (K.mul lam x3) nu)
      = K.add (K.add (pw K x3 3) (K.mul a (pw K x3 2))) (K.mul b x3)) :
    K.mul (K.mul x1 x2) x3 = K.mul nu nu := by
  have v := (vieta3 K hK _ _ _ x1 x2 x3 h12 h13 h23 (on_line_root K a b lam nu x1 p1)
    (on_line_root K a b lam nu x2 p2) (on_line_root K a b lam nu x3 p3)).2.2
  -- −ν² = −x₁x₂x₃
  have e : K.mul nu nu = K.neg (K.neg (K.mul nu nu)) := (neg_neg' K _).symm
  rw [e, v, neg_neg' K]

end DescentHom

#print axioms DescentHom.on_line_root
#print axioms DescentHom.collinear_square
