/-
  bsd/Halving.lean — T39 cycle 175: if x − e₁, x − e₂, x − e₃ are squares then x is the x-coordinate of a
  double, every commutative ring (converse of DoublingGen: kernel of the 2-descent map = 2E, x-level).

  Lean 4 core plus bsd/DoublingGen (f, f', x2, g, dbl_sq), lib/RingTac. Put eᵢ = x − rᵢ² and
      x_Q = x + r₁r₂ + r₁r₃ + r₂r₃,   y_Q = (r₁ + r₂)(r₁ + r₃)(r₂ + r₃).
    half_on    y_Q² = f(x_Q)                       (x_Q − eᵢ = (rᵢ + rⱼ)(rᵢ + rₖ))
    half_g     g(x_Q) = r₁ · 2y_Q                  ((x_Q − e₁)² − (e₁ − e₂)(e₁ − e₃) = 2r₁(r₁+r₂)(r₁+r₃)(r₂+r₃))
    halving    2y_Q·w = 1  ⇒  x₂(Q) = x            (with dbl_sq: x₂ − e₁ = (r₁·2y_Q·w)² = r₁²)
-/
import bsd.DoublingGen

namespace Halving
open DetChain LibRing TrianglePoint DoublingGen

variable {R : Type} (K : CRing R)

def e (x r : R) : R := K.add x (K.neg (sq K r))
def xQ (x r1 r2 r3 : R) : R := K.add (K.add (K.add x (K.mul r1 r2)) (K.mul r1 r3)) (K.mul r2 r3)
def yQ (r1 r2 r3 : R) : R := K.mul (K.mul (K.add r1 r2) (K.add r1 r3)) (K.add r2 r3)

theorem half_on (x r1 r2 r3 : R) :
    K.mul (yQ K r1 r2 r3) (yQ K r1 r2 r3) = f K (e K x r1) (e K x r2) (e K x r3) (xQ K x r1 r2 r3) := by
  unfold yQ f e xQ sq; lib_ring

theorem half_g (x r1 r2 r3 : R) :
    g K (e K x r1) (e K x r2) (e K x r3) (xQ K x r1 r2 r3) = K.mul r1 (two K (yQ K r1 r2 r3)) := by
  unfold g e xQ yQ sq two; lib_ring

/-- **Halving.** -/
theorem halving (x r1 r2 r3 w : R) (hw : K.mul (two K (yQ K r1 r2 r3)) w = K.one) :
    x2 K (e K x r1) (e K x r2) (e K x r3) (xQ K x r1 r2 r3) w = x := by
  have d := dbl_sq K (e K x r1) (e K x r2) (e K x r3) (xQ K x r1 r2 r3) (yQ K r1 r2 r3) w (half_on K x r1 r2 r3) hw
  rw [half_g K x r1 r2 r3,
    show sq K (K.mul (K.mul r1 (two K (yQ K r1 r2 r3))) w)
      = K.mul (sq K r1) (sq K (K.mul (two K (yQ K r1 r2 r3)) w)) by unfold sq; lib_ring,
    show sq K (K.mul (two K (yQ K r1 r2 r3)) w) = K.one by unfold sq; rw [hw]; lib_ring] at d
  -- d : x₂ − (x − r₁²) = r₁² · 1
  have e2 : x2 K (e K x r1) (e K x r2) (e K x r3) (xQ K x r1 r2 r3) w
      = K.add (K.add (x2 K (e K x r1) (e K x r2) (e K x r3) (xQ K x r1 r2 r3) w) (K.neg (e K x r1)))
          (e K x r1) := by lib_ring
  rw [e2, d]; unfold e; lib_ring

end Halving

#print axioms Halving.half_on
#print axioms Halving.half_g
#print axioms Halving.halving
