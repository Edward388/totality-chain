/-
  bsd/DblOn.lean — T39 (goal G289e-7b2): the tangent (doubling) point lies on the curve, over any commutative ring.
  With y² = f(x), 2y·w = 1, λ = f'(x)·w and x₂ = λ² + e₁ + e₂ + e₃ − 2x (bsd/DoublingGen.x2):
      y₂ = −(λ(x₂ − x) + y)  satisfies  y₂² = f(x₂).
    ident        f(t) − (l(t − x) + y)² = (f(x) − y²) + (f'(x) − 2yl)(t − x) + (t − x)²(t − (l² + s₁ − 2x))
    dbl_on       the doubled point is on the curve
    sq_cases     a² = b² ⇒ a = b ∨ a = −b             (no zero divisors)
    two_ne_of    a = b, a ≠ −b, 2 ≠ 0 ⇒ 2a ≠ 0
  Lean 4 core plus bsd/DoublingGen, bsd/DescentHomFull.
-/
import bsd.DoublingGen
import bsd.DescentHomFull

namespace DblOn
open DetChain LibRing TrianglePoint

variable {R : Type} (K : CRing R)

def lam (e1 e2 e3 x w : R) : R := K.mul (DoublingGen.f' K e1 e2 e3 x) w

def yD (e1 e2 e3 x y w : R) : R :=
  K.neg (K.add (K.mul (lam K e1 e2 e3 x w) (sub K (DoublingGen.x2 K e1 e2 e3 x w) x)) y)

theorem ident (e1 e2 e3 x y l t : R) :
    DescentHomFull.f K e1 e2 e3 t
      = K.add (K.mul (K.add (K.mul l (sub K t x)) y) (K.add (K.mul l (sub K t x)) y))
          (K.add (K.add (DescentHomFull.f K e1 e2 e3 x) (K.neg (K.mul y y)))
            (K.add (K.mul (K.add (DoublingGen.f' K e1 e2 e3 x) (K.neg (K.mul (two K y) l))) (sub K t x))
              (K.mul (K.mul (sub K t x) (sub K t x))
                (sub K t (K.add (K.add (K.mul l l) (K.add (K.add e1 e2) e3)) (K.neg (two K x))))))) := by
  unfold DescentHomFull.f DoublingGen.f' TrianglePoint.two LibRing.sub; lib_ring

/-- **The doubled point is on the curve.** -/
theorem dbl_on (e1 e2 e3 x y w : R) (hy : K.mul y y = DescentHomFull.f K e1 e2 e3 x)
    (hw : K.mul (two K y) w = K.one) :
    K.mul (yD K e1 e2 e3 x y w) (yD K e1 e2 e3 x y w)
      = DescentHomFull.f K e1 e2 e3 (DoublingGen.x2 K e1 e2 e3 x w) := by
  have I := ident K e1 e2 e3 x y (lam K e1 e2 e3 x w) (DoublingGen.x2 K e1 e2 e3 x w)
  have z1 : K.add (DescentHomFull.f K e1 e2 e3 x) (K.neg (K.mul y y)) = K.zero := by
    rw [hy]; lib_ring
  have z2 : K.add (DoublingGen.f' K e1 e2 e3 x) (K.neg (K.mul (two K y) (lam K e1 e2 e3 x w))) = K.zero := by
    unfold lam
    rw [show K.mul (two K y) (K.mul (DoublingGen.f' K e1 e2 e3 x) w)
        = K.mul (DoublingGen.f' K e1 e2 e3 x) (K.mul (two K y) w) by lib_ring, hw]
    lib_ring
  have z3 : sub K (DoublingGen.x2 K e1 e2 e3 x w)
      (K.add (K.add (K.mul (lam K e1 e2 e3 x w) (lam K e1 e2 e3 x w)) (K.add (K.add e1 e2) e3))
        (K.neg (two K x))) = K.zero := by
    unfold DoublingGen.x2 TrianglePoint.sq lam LibRing.sub; lib_ring
  rw [z1, z2, z3] at I
  rw [I]; unfold yD; lib_ring

theorem sq_cases (hK : NoZD K) (a b : R) (h : K.mul a a = K.mul b b) : a = b ∨ a = K.neg b := by
  have e : K.mul (sub K a b) (K.add a b) = K.zero := by
    calc K.mul (sub K a b) (K.add a b) = K.add (K.mul a a) (K.neg (K.mul b b)) := by
          unfold LibRing.sub; lib_ring
      _ = K.add (K.mul b b) (K.neg (K.mul b b)) := by rw [h]
      _ = K.zero := by lib_ring
  cases hK _ _ e with
  | inl h1 => exact Or.inl (by
      calc a = K.add (sub K a b) b := by unfold LibRing.sub; lib_ring
        _ = K.add K.zero b := by rw [h1]
        _ = b := by lib_ring)
  | inr h1 => exact Or.inr (by
      calc a = K.add (K.add a b) (K.neg b) := by lib_ring
        _ = K.add K.zero (K.neg b) := by rw [h1]
        _ = K.neg b := by lib_ring)

theorem two_ne_of (hK : NoZD K) (h2 : two K K.one ≠ K.zero) (a b : R) (hab : a = b) (hne : a ≠ K.neg b) :
    two K a ≠ K.zero := fun h => by
  have e : K.mul (two K K.one) a = K.zero := by
    calc K.mul (two K K.one) a = two K a := by unfold TrianglePoint.two; lib_ring
      _ = K.zero := h
  cases hK _ _ e with
  | inl h1 => exact h2 h1
  | inr h1 =>
    apply hne
    calc a = K.zero := h1
      _ = K.neg K.zero := by lib_ring
      _ = K.neg a := by rw [h1]
      _ = K.neg b := by rw [hab]

end DblOn

#print axioms DblOn.ident
#print axioms DblOn.dbl_on
#print axioms DblOn.sq_cases
#print axioms DblOn.two_ne_of
