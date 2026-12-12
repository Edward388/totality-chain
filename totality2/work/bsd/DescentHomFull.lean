/-
  bsd/DescentHomFull.lean — T39 cycle 178: the full 2-descent map is a homomorphism (collinear form), every
  curve y² = (x − e₁)(x − e₂)(x − e₃) over an integral domain.

  Lean 4 core plus lib/Vieta3 (factor3), lib/RingTac. Three points with distinct x-coordinates x₁, x₂, x₃ on one
  line y = λx + ν (P + Q + R = O) satisfy, for every root e of the cubic (e ∈ {e₁, e₂, e₃}),
      (x₁ − e)(x₂ − e)(x₃ − e) = (λe + ν)² ,
  so each coordinate x ↦ x − eᵢ of the descent map sends P + Q + R = O to a square (DescentHom: the case e = 0
  of y² = x³ + ax² + bx). With DoublingGen and Halving: the map E(K)/2E(K) → (K*/K*²)³ is a well-defined
  homomorphism with kernel 2E on the generic points.
-/
import lib.Vieta3

namespace DescentHomFull
open DetChain LibRing LibVieta

variable {R : Type} (K : CRing R)

def f (e1 e2 e3 x : R) : R :=
  K.mul (K.mul (sub K x e1) (sub K x e2)) (sub K x e3)

def c2 (e1 e2 e3 l : R) : R := K.neg (K.add (K.add (K.add e1 e2) e3) (K.mul l l))
def c1 (e1 e2 e3 l n : R) : R :=
  sub K (K.add (K.add (K.mul e1 e2) (K.mul e1 e3)) (K.mul e2 e3)) (K.add (K.mul l n) (K.mul l n))
def c0 (e1 e2 e3 n : R) : R := K.neg (K.add (K.mul (K.mul e1 e2) e3) (K.mul n n))

theorem cubic_eq (e1 e2 e3 l n t : R) :
    cubic K (c2 K e1 e2 e3 l) (c1 K e1 e2 e3 l n) (c0 K e1 e2 e3 n) t
      = sub K (f K e1 e2 e3 t) (K.mul (K.add (K.mul l t) n) (K.add (K.mul l t) n)) := by
  unfold cubic c2 c1 c0 f; lib_ring

theorem root_of_on (e1 e2 e3 l n x y : R) (hl : y = K.add (K.mul l x) n) (hc : K.mul y y = f K e1 e2 e3 x) :
    cubic K (c2 K e1 e2 e3 l) (c1 K e1 e2 e3 l n) (c0 K e1 e2 e3 n) x = K.zero := by
  rw [cubic_eq, ← hl, ← hc]; lib_ring

/-- **Collinear points: product of the descent images is a square, at every root.** -/
theorem collinear_sq (hK : NoZD K) (e1 e2 e3 l n x1 x2 x3 y1 y2 y3 : R)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (l1 : y1 = K.add (K.mul l x1) n) (l2 : y2 = K.add (K.mul l x2) n) (l3 : y3 = K.add (K.mul l x3) n)
    (o1 : K.mul y1 y1 = f K e1 e2 e3 x1) (o2 : K.mul y2 y2 = f K e1 e2 e3 x2) (o3 : K.mul y3 y3 = f K e1 e2 e3 x3)
    (e : R) (he : e = e1 ∨ e = e2 ∨ e = e3) :
    K.mul (K.mul (sub K x1 e) (sub K x2 e)) (sub K x3 e) = K.mul (K.add (K.mul l e) n) (K.add (K.mul l e) n) := by
  have fac := factor3 K hK _ _ _ x1 x2 x3 h12 h13 h23 (root_of_on K e1 e2 e3 l n x1 y1 l1 o1)
    (root_of_on K e1 e2 e3 l n x2 y2 l2 o2) (root_of_on K e1 e2 e3 l n x3 y3 l3 o3) e
  rw [cubic_eq] at fac
  have f0 : f K e1 e2 e3 e = K.zero := by
    rcases he with h | h | h <;> (rw [h]; unfold f; lib_ring)
  rw [f0] at fac
  -- 0 − (λe+ν)² = (e − x₁)(e − x₂)(e − x₃)
  have g : K.mul (K.mul (sub K x1 e) (sub K x2 e)) (sub K x3 e)
      = K.neg (K.mul (K.mul (sub K e x1) (sub K e x2)) (sub K e x3)) := by lib_ring
  rw [g, ← fac]; lib_ring

end DescentHomFull

#print axioms DescentHomFull.cubic_eq
#print axioms DescentHomFull.root_of_on
#print axioms DescentHomFull.collinear_sq
