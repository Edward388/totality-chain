/-
  bsd/TrianglePoint.lean — T39 cycle 166: a right triangle gives a point on the congruent-number curve,
  every commutative ring.

  Lean 4 core plus lib/RingTac. If a² + b² = c² (area n = ab/2, N = 2ab = 4n), then on E_N : Y² = X³ − N²X
      X = c²,  Y = c(b² − a²)        (the point (c²/4, c(b² − a²)/8) of E_n, scaled by 4 and 8)
  and X, X − N, X + N are the squares c², (a − b)², (a + b)²: by Doubling (x₂, x₂ ∓ n squares) this is the
  shape of a doubled point — the classical fact that the triangle point lies in 2E(Q).
-/
import lib.RingTac

namespace TrianglePoint
open DetChain LibRing

variable {R : Type} (K : CRing R)

def sq (x : R) : R := K.mul x x
def two (x : R) : R := K.add x x

theorem triangle_point (a b c : R) (h : K.add (sq K a) (sq K b) = sq K c) :
    sq K (K.mul c (K.add (sq K b) (K.neg (sq K a))))
      = K.add (K.mul (sq K c) (sq K (sq K c))) (K.neg (K.mul (sq K (two K (K.mul a b))) (sq K c))) := by
  rw [show sq K (K.mul c (K.add (sq K b) (K.neg (sq K a))))
      = K.mul (sq K c) (sq K (K.add (sq K b) (K.neg (sq K a)))) by unfold sq; lib_ring,
    show K.add (K.mul (sq K c) (sq K (sq K c))) (K.neg (K.mul (sq K (two K (K.mul a b))) (sq K c)))
      = K.mul (sq K c) (K.add (sq K (sq K c)) (K.neg (sq K (two K (K.mul a b))))) by unfold sq; lib_ring,
    ← h]
  unfold sq two; lib_ring

theorem shifts (a b c : R) (h : K.add (sq K a) (sq K b) = sq K c) :
    K.add (sq K c) (K.neg (two K (K.mul a b))) = sq K (K.add a (K.neg b)) ∧
    K.add (sq K c) (two K (K.mul a b)) = sq K (K.add a b) := by
  rw [← h]; unfold sq two
  exact ⟨by lib_ring, by lib_ring⟩

end TrianglePoint

#print axioms TrianglePoint.triangle_point
#print axioms TrianglePoint.shifts
