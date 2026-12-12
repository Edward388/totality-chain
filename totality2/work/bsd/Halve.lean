/-
  bsd/Halve.lean — T39 (goal G906a1): halving on E_n : y² = x(x − n)(x + n) without the descent exact sequence.
  If x = a², x − n = b², x + n = c² (so n = a² − b² and c² = 2a² − b²), put
      X := a² + ab + ac + bc,    Y := (a + b)(a + c)(b + c).
    halve_x0      X       = (a + b)(a + c)
    halve_xm      X − n   = (b + a)(b + c)
    halve_xp      X + n   = (c + a)(c + b)
    halve_on      Y² = X(X − n)(X + n)                 (R = (X, Y) is on the curve)
    halve_dbl     X² + n² = 2aY                        (so x(2R) = ((X² + n²)/(2Y))² = a² = x)
  Identities over any commutative ring; the relation c² = 2a² − b² enters through an explicit cofactor
  (Y² − X(X − n)(X + n) = (c² − 2a² + b²)(a + b)²(a + c)(b + c), X² + n² − 2aY = −(c² − 2a² + b²)(a − b)(a + b)).
  Lean 4 core plus lib/RingTac (lib_ring).
-/
import lib.RingTac

namespace Halve
open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- n = a² − b². -/
def nn (a b : R) : R := sub K (K.mul a a) (K.mul b b)

/-- x-coordinate of the half point. -/
def hX (a b c : R) : R := K.add (K.add (K.add (K.mul a a) (K.mul a b)) (K.mul a c)) (K.mul b c)

/-- y-coordinate of the half point. -/
def hY (a b c : R) : R := K.mul (K.mul (K.add a b) (K.add a c)) (K.add b c)

/-- The relation c² = 2a² − b². -/
def rel (a b : R) : R := sub K (K.add (K.mul a a) (K.mul a a)) (K.mul b b)

theorem halve_x0 (a b c : R) : hX K a b c = K.mul (K.add a b) (K.add a c) := by
  unfold hX; lib_ring

theorem halve_xm (a b c : R) : sub K (hX K a b c) (nn K a b) = K.mul (K.add b a) (K.add b c) := by
  unfold hX nn; lib_ring

theorem halve_xp (a b c : R) (hc : K.mul c c = rel K a b) :
    K.add (hX K a b c) (nn K a b) = K.mul (K.add c a) (K.add c b) := by
  have key : K.add (hX K a b c) (nn K a b)
      = K.add (K.mul (K.add c a) (K.add c b)) (sub K (rel K a b) (K.mul c c)) := by
    unfold hX nn rel; lib_ring
  rw [key, hc]; lib_ring

theorem halve_on (a b c : R) (hc : K.mul c c = rel K a b) :
    K.mul (hY K a b c) (hY K a b c)
      = K.mul (K.mul (hX K a b c) (sub K (hX K a b c) (nn K a b))) (K.add (hX K a b c) (nn K a b)) := by
  have key : K.mul (hY K a b c) (hY K a b c)
      = K.add (K.mul (K.mul (hX K a b c) (sub K (hX K a b c) (nn K a b))) (K.add (hX K a b c) (nn K a b)))
          (K.mul (sub K (K.mul c c) (rel K a b))
            (K.mul (K.mul (K.mul (K.add a b) (K.add a b)) (K.add a c)) (K.add b c))) := by
    unfold hY hX nn rel; lib_ring
  rw [key, hc]; lib_ring

theorem halve_dbl (a b c : R) (hc : K.mul c c = rel K a b) :
    K.add (K.mul (hX K a b c) (hX K a b c)) (K.mul (nn K a b) (nn K a b))
      = K.mul (K.add a a) (hY K a b c) := by
  have key : K.add (K.mul (hX K a b c) (hX K a b c)) (K.mul (nn K a b) (nn K a b))
      = K.add (K.mul (K.add a a) (hY K a b c))
          (K.neg (K.mul (sub K (K.mul c c) (rel K a b)) (K.mul (sub K a b) (K.add a b)))) := by
    unfold hY hX nn rel; lib_ring
  rw [key, hc]; lib_ring

end Halve

#print axioms Halve.halve_x0
#print axioms Halve.halve_xm
#print axioms Halve.halve_xp
#print axioms Halve.halve_on
#print axioms Halve.halve_dbl
