/-
  T328. found/RootPDE -- partial differential equations, a branch: the classification of
  second-order operators.

  Functions on the lattice are the function space of T320; the derivatives are the
  commuting difference operators of T321. A second-order operator in two variables,
  a d_xx + 2 b d_xy + c d_yy, is elliptic, parabolic or hyperbolic as its discriminant
  b^2 - a c is negative, zero or positive.
    * under the linear change of variables (x, y) -> (p x + q y, r x + s y) the
      coefficients become a', b', c' and the discriminant becomes
      (p s - q r)^2 (b^2 - a c): the type does not depend on the coordinates;
    * Laplace (1, 0, 1) is elliptic, heat (1, 0, 0) parabolic, wave (1, 0, -1) hyperbolic;
    * the second difference u(x+1) - 2 u(x) + u(x-1) is the lattice d_xx.
  Navier-Stokes is not repeated; it is linked from the section text.
  Written with ASCII forms only. CIC dependence: none.
-/
import lib.IntRing

namespace Found.RootPDE

open LibInt

/-- The discriminant b^2 - a c of a d_xx + 2 b d_xy + c d_yy. -/
def disc (a b c : Int) : Int := b * b - a * c

/-- The coefficients after the change of variables (x, y) -> (p x + q y, r x + s y). -/
def a' (a b c p q : Int) : Int := a * p * p + 2 * b * p * q + c * q * q
def b' (a b c p q r s : Int) : Int := a * p * r + b * (p * s + q * r) + c * q * s
def c' (a b c r s : Int) : Int := a * r * r + 2 * b * r * s + c * s * s

/-- The discriminant changes by the square of the Jacobian determinant. -/
theorem disc_change (a b c p q r s : Int) :
    disc (a' a b c p q) (b' a b c p q r s) (c' a b c r s) = (p * s - q * r) * (p * s - q * r) * disc a b c := by
  unfold disc a' b' c'
  lib_int

/-- The type: 0 elliptic, 1 parabolic, 2 hyperbolic, read from the sign of the discriminant. -/
def kind (a b c : Int) : Nat :=
  match disc a b c with
  | Int.ofNat 0 => 1
  | Int.ofNat (_ + 1) => 2
  | Int.negSucc _ => 0

theorem laplace_elliptic : kind 1 0 1 = 0 := rfl
theorem heat_parabolic : kind 1 0 0 = 1 := rfl
theorem wave_hyperbolic : kind 1 0 (-1) = 2 := rfl

/-- The lattice d_xx: the second difference. -/
def d2 (u : Int -> Int) (x : Int) : Int := u (x + 1) + -2 * u x + u (x + -1)

/-- It vanishes on straight lines, as d_xx does. -/
theorem d2_linear (m k x : Int) : d2 (fun t => m * t + k) x = 0 := by
  show m * (x + 1) + k + -2 * (m * x + k) + (m * (x + -1) + k) = 0
  lib_int

end Found.RootPDE

#print axioms Found.RootPDE.disc_change
#print axioms Found.RootPDE.laplace_elliptic
#print axioms Found.RootPDE.heat_parabolic
#print axioms Found.RootPDE.wave_hyperbolic
#print axioms Found.RootPDE.d2_linear
