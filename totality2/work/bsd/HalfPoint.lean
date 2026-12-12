/-
  bsd/HalfPoint.lean — T39 cycle 169: the triangle point is explicitly a double, every commutative ring.

  Lean 4 core plus bsd/TrianglePoint (sq, two), lib/RingTac. For a² + b² = c² and N = 2ab, on Y² = X³ − N²X put
      Q = (x_Q, y_Q) = (2a(a + c), 4a²(a + c)).
    half_on     y_Q² = x_Q³ − N² x_Q                     (Q is on the curve)
    half_dbl    x_Q² + N² = c · 2y_Q                     (so x(2Q) = ((x_Q² + N²)/(2y_Q))² = c² = X(P))
  i.e. the triangle point P = (c², c(b² − a²)) of TrianglePoint is ±2Q: congruent-number points coming from
  triangles are divisible by 2 in E(Q) (consistent with Doubling: X, X ∓ N are squares).
-/
import bsd.TrianglePoint

namespace HalfPoint
open DetChain LibRing TrianglePoint

variable {R : Type} (K : CRing R)

def xQ (a c : R) : R := two K (K.mul a (K.add a c))
def yQ (a c : R) : R := two K (two K (K.mul (sq K a) (K.add a c)))

theorem half_on (a b c : R) (h : K.add (sq K a) (sq K b) = sq K c) :
    sq K (yQ K a c) = K.add (K.mul (xQ K a c) (sq K (xQ K a c)))
      (K.neg (K.mul (sq K (two K (K.mul a b))) (xQ K a c))) := by
  -- difference = 8 a³ (a + c) · (c² − a² − b²)
  have e : K.add (K.mul (xQ K a c) (sq K (xQ K a c))) (K.neg (K.mul (sq K (two K (K.mul a b))) (xQ K a c)))
      = K.add (sq K (yQ K a c))
          (K.mul (two K (two K (two K (K.mul (K.mul a (sq K a)) (K.add a c)))))
            (K.add (sq K c) (K.neg (K.add (sq K a) (sq K b))))) := by
    unfold xQ yQ sq two; lib_ring
  rw [e, h]; unfold sq two; lib_ring

theorem half_dbl (a b c : R) (h : K.add (sq K a) (sq K b) = sq K c) :
    K.add (sq K (xQ K a c)) (sq K (two K (K.mul a b))) = K.mul c (two K (yQ K a c)) := by
  -- difference = 4a² (a² + b² − c²)
  have e : K.add (sq K (xQ K a c)) (sq K (two K (K.mul a b)))
      = K.add (K.mul c (two K (yQ K a c)))
          (K.mul (two K (two K (sq K a))) (K.add (K.add (sq K a) (sq K b)) (K.neg (sq K c)))) := by
    unfold xQ yQ sq two; lib_ring
  rw [e, h]; unfold sq two; lib_ring

end HalfPoint

#print axioms HalfPoint.half_on
#print axioms HalfPoint.half_dbl
