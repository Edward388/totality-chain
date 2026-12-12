/-
  bsd/TorsionShift.lean — T39 cycle 184: translation by a 2-torsion point and the descent map, every
  commutative ring (the torsion half of the homomorphism property).

  Lean 4 core plus bsd/DescentHomFull (f), lib/RingTac. On y² = f(x) = (x − e₁)(x − e₂)(x − e₃), T₁ = (e₁, 0),
  D = (e₁ − e₂)(e₁ − e₃), w(x − e₁) = 1 and v·y = 1 (P not 2-torsion), the point P + T₁ is
      x′ = e₁ + D w,   y′ = −y D w².
    shift_on   y′² = f(x′)
    shift_c1   x′ − e₁ = D (x − e₁) · w²                    (δ₁(P + T₁) = δ₁(T₁) δ₁(P) mod squares, δ₁(T₁) := D)
    shift_c2   x′ − e₂ = (e₁ − e₂)(x − e₂) · ((x − e₃) v)²    (δ₂(P + T₁) = δ₂(T₁) δ₂(P) mod squares)
  (e₃ by symmetry.) With DescentHomFull (collinear generic points) this is the homomorphism property of
  E(K) → (K*/K*²)³ with the standard convention at the 2-torsion points.
-/
import bsd.DescentHomFull

namespace TorsionShift
open DetChain LibRing DescentHomFull

variable {R : Type} (K : CRing R)

def D (e1 e2 e3 : R) : R := K.mul (sub K e1 e2) (sub K e1 e3)
def xs (e1 e2 e3 w : R) : R := K.add e1 (K.mul (D K e1 e2 e3) w)
def ys (e1 e2 e3 y w : R) : R := K.neg (K.mul (K.mul y (D K e1 e2 e3)) (K.mul w w))

theorem shift_on (e1 e2 e3 x y w : R) (hy : K.mul y y = f K e1 e2 e3 x) (hw : K.mul w (sub K x e1) = K.one) :
    K.mul (ys K e1 e2 e3 y w) (ys K e1 e2 e3 y w) = f K e1 e2 e3 (xs K e1 e2 e3 w) := by
  -- both sides equal D² w³ (x − e₂)(x − e₃) · [w (x − e₁)]-normalised; replace 1 by w(x − e₁)
  have e1' : f K e1 e2 e3 (xs K e1 e2 e3 w)
      = K.mul (K.mul (K.mul (D K e1 e2 e3) w) (K.add (sub K e1 e2) (K.mul (D K e1 e2 e3) w)))
          (K.add (sub K e1 e3) (K.mul (D K e1 e2 e3) w)) := by unfold f xs; lib_ring
  have e2' : K.add (sub K e1 e2) (K.mul (D K e1 e2 e3) w) = K.mul (K.mul (sub K e1 e2) (sub K x e3)) w := by
    rw [show K.add (sub K e1 e2) (K.mul (D K e1 e2 e3) w)
        = K.add (K.mul (sub K e1 e2) (K.mul w (sub K x e1))) (K.mul (D K e1 e2 e3) w) by rw [hw]; lib_ring]
    unfold D; lib_ring
  have e3' : K.add (sub K e1 e3) (K.mul (D K e1 e2 e3) w) = K.mul (K.mul (sub K e1 e3) (sub K x e2)) w := by
    rw [show K.add (sub K e1 e3) (K.mul (D K e1 e2 e3) w)
        = K.add (K.mul (sub K e1 e3) (K.mul w (sub K x e1))) (K.mul (D K e1 e2 e3) w) by rw [hw]; lib_ring]
    unfold D; lib_ring
  rw [e1', e2', e3']
  have l : K.mul (ys K e1 e2 e3 y w) (ys K e1 e2 e3 y w)
      = K.mul (K.mul (K.mul (D K e1 e2 e3) (D K e1 e2 e3)) (K.mul (K.mul w w) (K.mul w w))) (K.mul y y) := by
    unfold ys; lib_ring
  rw [l, hy]
  rw [show K.mul (K.mul (K.mul (D K e1 e2 e3) (D K e1 e2 e3)) (K.mul (K.mul w w) (K.mul w w))) (f K e1 e2 e3 x)
      = K.mul (K.mul (K.mul (D K e1 e2 e3) (D K e1 e2 e3)) (K.mul (K.mul w w) w))
          (K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul w (sub K x e1))) by unfold f; lib_ring, hw]
  unfold D; lib_ring

theorem shift_c1 (e1 e2 e3 x w : R) (hw : K.mul w (sub K x e1) = K.one) :
    sub K (xs K e1 e2 e3 w) e1 = K.mul (K.mul (D K e1 e2 e3) (sub K x e1)) (K.mul w w) := by
  rw [show K.mul (K.mul (D K e1 e2 e3) (sub K x e1)) (K.mul w w)
      = K.mul (K.mul (D K e1 e2 e3) w) (K.mul w (sub K x e1)) by lib_ring, hw]
  unfold xs; lib_ring

theorem shift_c2 (e1 e2 e3 x y w v : R) (hy : K.mul y y = f K e1 e2 e3 x) (hw : K.mul w (sub K x e1) = K.one)
    (hv : K.mul v y = K.one) :
    sub K (xs K e1 e2 e3 w) e2 = K.mul (K.mul (sub K e1 e2) (sub K x e2)) (K.mul (K.mul (sub K x e3) v) (K.mul (sub K x e3) v)) := by
  -- (x − e₂)(x − e₃) v² = w
  have s1 : K.mul (K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul v v)) (sub K x e1) = K.one := by
    rw [show K.mul (K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul v v)) (sub K x e1)
        = K.mul (K.mul v v) (f K e1 e2 e3 x) by unfold f; lib_ring, ← hy,
      show K.mul (K.mul v v) (K.mul y y) = K.mul (K.mul v y) (K.mul v y) by lib_ring, hv]
    lib_ring
  have s2 : K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul v v) = w := by
    rw [show K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul v v)
        = K.mul (K.mul (K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul v v)) (sub K x e1)) w by
          rw [show K.mul (K.mul (K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul v v)) (sub K x e1)) w
              = K.mul (K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul v v)) (K.mul w (sub K x e1)) by lib_ring, hw]
          lib_ring, s1]
    lib_ring
  rw [show K.mul (K.mul (sub K e1 e2) (sub K x e2)) (K.mul (K.mul (sub K x e3) v) (K.mul (sub K x e3) v))
      = K.mul (K.mul (sub K e1 e2) (sub K x e3)) (K.mul (K.mul (sub K x e2) (sub K x e3)) (K.mul v v)) by lib_ring, s2]
  rw [show sub K (xs K e1 e2 e3 w) e2
      = K.add (K.mul (sub K e1 e2) (K.mul w (sub K x e1))) (K.mul (D K e1 e2 e3) w) by rw [hw]; unfold xs; lib_ring]
  unfold D; lib_ring

end TorsionShift

#print axioms TorsionShift.shift_on
#print axioms TorsionShift.shift_c1
#print axioms TorsionShift.shift_c2
