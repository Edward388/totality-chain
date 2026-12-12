/-
  bsd/DoublingGen.lean — T39 cycle 172: the doubling map lands in the squares, every curve with full
  2-torsion y² = (x − e₁)(x − e₂)(x − e₃), every commutative ring.

  Lean 4 core plus bsd/TrianglePoint (sq, two), lib/RingTac. With λ = f′(x)·w, w·2y = 1 and
  x₂ = λ² + (e₁ + e₂ + e₃) − 2x (the tangent construction):
      x₂ − e₁ = (((x − e₁)² − (e₁ − e₂)(e₁ − e₃)) · w)²
  (core: f′(x)² + 4(e₁ + e₂ + e₃ − 2x − e₁) f(x) = ((x − e₁)² − (e₁ − e₂)(e₁ − e₃))²). By symmetry the same holds
  for e₂, e₃: the 2-descent map x ↦ (x − e₁, x − e₂, x − e₃) mod squares kills 2E(K). Generalises Doubling
  (e = 0, ±n).
-/
import bsd.TrianglePoint

namespace DoublingGen
open DetChain LibRing TrianglePoint

variable {R : Type} (K : CRing R)

def f (e1 e2 e3 x : R) : R :=
  K.mul (K.add x (K.neg e1)) (K.mul (K.add x (K.neg e2)) (K.add x (K.neg e3)))
def f' (e1 e2 e3 x : R) : R :=
  K.add (K.add (K.mul (K.add x (K.neg e2)) (K.add x (K.neg e3))) (K.mul (K.add x (K.neg e1)) (K.add x (K.neg e3))))
    (K.mul (K.add x (K.neg e1)) (K.add x (K.neg e2)))
def x2 (e1 e2 e3 x w : R) : R :=
  K.add (sq K (K.mul (f' K e1 e2 e3 x) w)) (K.add (K.add (K.add e1 e2) e3) (K.neg (two K x)))
def g (e1 e2 e3 x : R) : R :=
  K.add (sq K (K.add x (K.neg e1))) (K.neg (K.mul (K.add e1 (K.neg e2)) (K.add e1 (K.neg e3))))

theorem core (e1 e2 e3 x : R) :
    K.add (sq K (f' K e1 e2 e3 x))
      (K.mul (two K (two K (K.add (K.add (K.add e1 e2) e3) (K.add (K.neg (two K x)) (K.neg e1))))) (f K e1 e2 e3 x))
      = sq K (g K e1 e2 e3 x) := by
  unfold f f' g sq two; lib_ring

/-- **x₂ − e₁ is a square.** -/
theorem dbl_sq (e1 e2 e3 x y w : R) (hy : K.mul y y = f K e1 e2 e3 x) (hw : K.mul (two K y) w = K.one) :
    K.add (x2 K e1 e2 e3 x w) (K.neg e1) = sq K (K.mul (g K e1 e2 e3 x) w) := by
  have e : K.add (x2 K e1 e2 e3 x w) (K.neg e1)
      = K.add (sq K (K.mul (f' K e1 e2 e3 x) w))
          (K.mul (K.add (K.add (K.add e1 e2) e3) (K.add (K.neg (two K x)) (K.neg e1)))
            (K.mul (K.mul (two K y) w) (K.mul (two K y) w))) := by
    rw [hw]; unfold x2; lib_ring
  rw [e]
  have e2 : K.add (sq K (K.mul (f' K e1 e2 e3 x) w))
        (K.mul (K.add (K.add (K.add e1 e2) e3) (K.add (K.neg (two K x)) (K.neg e1)))
          (K.mul (K.mul (two K y) w) (K.mul (two K y) w)))
      = K.mul (K.mul w w) (K.add (sq K (f' K e1 e2 e3 x))
          (K.mul (two K (two K (K.add (K.add (K.add e1 e2) e3) (K.add (K.neg (two K x)) (K.neg e1))))) (K.mul y y))) := by
    unfold sq two; lib_ring
  rw [e2, hy, core]
  unfold sq; lib_ring

end DoublingGen

#print axioms DoublingGen.core
#print axioms DoublingGen.dbl_sq
