/-
  bsd/TorTrans.lean — T39 (goal G289e-7b): translation by a point T₁ = (e₁, 0) of E[2] on y² = (x − e₁)(x − e₂)(x − e₃),
  over any commutative ring, with v an inverse of x − e₁ and A = (e₁ − e₂)(e₁ − e₃):
      x(P + T₁) = e₁ + A·v,   y(P + T₁) = −A·y·v².
    tor_on    P + T₁ is on the curve
    tor_d1    x(P + T₁) − e₁ = A·(x − e₁)·v²
    tor_d2    x(P + T₁) − e₂ = (e₁ − e₂)(x − e₃)(x − e₁)·v²
    tor_d3    x(P + T₁) − e₃ = (e₁ − e₃)(x − e₂)(x − e₁)·v²
  so the 2-descent class of P + T₁ is the class of P times the class of T₁ (with (x − e₂)(x − e₃) ≡ x − e₁ mod squares).
  Lean 4 core plus bsd/DescentHomFull, lib/RingTac.
-/
import bsd.DescentHomFull

namespace TorTrans
open DetChain LibRing

variable {R : Type} (K : CRing R)

def A (e1 e2 e3 : R) : R := K.mul (sub K e1 e2) (sub K e1 e3)
def xT (e1 e2 e3 v : R) : R := K.add e1 (K.mul (A K e1 e2 e3) v)
def yT (e1 e2 e3 y v : R) : R := K.neg (K.mul (K.mul (A K e1 e2 e3) y) (K.mul v v))

theorem tor_on (e1 e2 e3 x y v : R) (o : K.mul y y = DescentHomFull.f K e1 e2 e3 x)
    (hv : K.mul (sub K x e1) v = K.one) :
    K.mul (yT K e1 e2 e3 y v) (yT K e1 e2 e3 y v) = DescentHomFull.f K e1 e2 e3 (xT K e1 e2 e3 v) := by
  have l : K.mul (yT K e1 e2 e3 y v) (yT K e1 e2 e3 y v)
      = K.mul (K.mul (K.mul (A K e1 e2 e3) (A K e1 e2 e3)) (K.mul (K.mul v v) (K.mul v v))) (K.mul y y) := by
    unfold yT; lib_ring
  have r : DescentHomFull.f K e1 e2 e3 (xT K e1 e2 e3 v)
      = K.mul (K.mul (K.mul (A K e1 e2 e3) v) K.one)
          (K.mul (K.add (K.mul (sub K e1 e2) K.one) (K.mul (A K e1 e2 e3) v))
            (K.add (K.mul (sub K e1 e3) K.one) (K.mul (A K e1 e2 e3) v))) := by
    unfold DescentHomFull.f xT LibRing.sub; lib_ring
  rw [l, r, o, ← hv]
  unfold DescentHomFull.f A LibRing.sub; lib_ring

theorem tor_d1 (e1 e2 e3 x v : R) (hv : K.mul (sub K x e1) v = K.one) :
    sub K (xT K e1 e2 e3 v) e1 = K.mul (K.mul (A K e1 e2 e3) (sub K x e1)) (K.mul v v) := by
  have l : sub K (xT K e1 e2 e3 v) e1 = K.mul (K.mul (A K e1 e2 e3) v) K.one := by
    unfold xT LibRing.sub; lib_ring
  rw [l, ← hv]; lib_ring

theorem tor_d2 (e1 e2 e3 x v : R) (hv : K.mul (sub K x e1) v = K.one) :
    sub K (xT K e1 e2 e3 v) e2
      = K.mul (K.mul (K.mul (sub K e1 e2) (sub K x e3)) (sub K x e1)) (K.mul v v) := by
  have l : sub K (xT K e1 e2 e3 v) e2
      = K.mul (K.add (K.mul (sub K e1 e2) K.one) (K.mul (A K e1 e2 e3) v)) K.one := by
    unfold xT LibRing.sub; lib_ring
  rw [l, ← hv]
  unfold A LibRing.sub; lib_ring

theorem tor_d3 (e1 e2 e3 x v : R) (hv : K.mul (sub K x e1) v = K.one) :
    sub K (xT K e1 e2 e3 v) e3
      = K.mul (K.mul (K.mul (sub K e1 e3) (sub K x e2)) (sub K x e1)) (K.mul v v) := by
  have l : sub K (xT K e1 e2 e3 v) e3
      = K.mul (K.add (K.mul (sub K e1 e3) K.one) (K.mul (A K e1 e2 e3) v)) K.one := by
    unfold xT LibRing.sub; lib_ring
  rw [l, ← hv]
  unfold A LibRing.sub; lib_ring

end TorTrans

#print axioms TorTrans.tor_on
#print axioms TorTrans.tor_d1
#print axioms TorTrans.tor_d2
#print axioms TorTrans.tor_d3
