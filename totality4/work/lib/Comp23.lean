/-
  lib/Comp23.lean — T46 shared library (G2290, for agent1 T49 and agent3 T45): Gauss composition in the class group
  of discriminant −23 (order 3), as explicit bilinear identities over ℤ
  (f₀ = x² + xy + 6y², f₁ = 2x² + xy + 3y², f₁′ = 2x² − xy + 3y²):
    sq1      f₁(a, b)·f₁(c, d) = f₁′(−ac + ad + bc + 2bd, −ac − ad − bc + bd)     ([f₁]² = [f₁′] = [f₁]⁻¹)
    inv1     f₁(a, b)·f₁′(c, d) = f₀(−2ac − bc + 3bd, ad + bc)                     ([f₁][f₁′] = [f₀])
    cube1    hence f₁(a,b)·f₁(c,d)·f₁(e,g) is represented by f₀                      ([f₁]³ = 1)
  Lean 4 core only, proofs by lib_int, no axioms.
-/
import lib.IntRing

namespace LibComp23
open LibInt

def f0 (x y : Int) : Int := x * x + x * y + 6 * (y * y)
def f1 (x y : Int) : Int := 2 * (x * x) + x * y + 3 * (y * y)
def f1' (x y : Int) : Int := 2 * (x * x) - x * y + 3 * (y * y)

/-- **[f₁]² = [f₁′]**: an explicit composition identity. -/
theorem sq1 (a b c d : Int) :
    f1 a b * f1 c d = f1' (-(a * c) + a * d + b * c + 2 * (b * d)) (-(a * c) - a * d - b * c + b * d) := by
  unfold f1 f1'; lib_int

/-- **[f₁][f₁′] = [f₀]**. -/
theorem inv1 (a b c d : Int) : f1 a b * f1' c d = f0 (-(2 * (a * c)) - b * c + 3 * (b * d)) (a * d + b * c) := by
  unfold f1 f1' f0; lib_int

/-- **[f₁]³ = 1**: a product of three values of f₁ is a value of f₀. -/
theorem cube1 (a b c d e g : Int) : ∃ x y : Int, f1 a b * f1 c d * f1 e g = f0 x y := by
  let u := -(a * c) + a * d + b * c + 2 * (b * d)
  let v := -(a * c) - a * d - b * c + b * d
  refine ⟨-(2 * (e * u)) - g * u + 3 * (g * v), e * v + g * u, ?_⟩
  have h1 : f1 a b * f1 c d * f1 e g = f1 e g * f1' u v :=
    (congrArg (· * f1 e g) (sq1 a b c d)).trans (by lib_int)
  exact h1.trans (inv1 e g u v)

end LibComp23

#print axioms LibComp23.sq1
#print axioms LibComp23.inv1
#print axioms LibComp23.cube1
