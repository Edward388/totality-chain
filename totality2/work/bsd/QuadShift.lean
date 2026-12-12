/-
  bsd/QuadShift.lean — T39 (goal G289e-5, piece a): a binary quadratic form at X = p·a + x, Z = p·b + z differs
  from any representative with coefficients shifted by multiples of p by an explicit multiple of p:
    quad_shift   Q(pa + x, pb + z) − Q′(x, z) = p·K,   Q = (α, β, γ),  Q′ = (α + p·kα, β + p·kβ, γ + p·kγ),
  so G(X, Z) is congruent mod p to the residue polynomial of the tables in bsd/Res97.
  Lean 4 core plus lib/Gcd (IDv), lib/IntRing (lib_int).
-/
import lib.Gcd

namespace QuadShift
open LibGcd LibInt

def Q (α β γ X Z : Int) : Int := α * X * X + β * X * Z + γ * Z * Z

/-- **Q(pa + x, pb + z) − Q′(x, z) = p·K** -/
theorem quad_shift (p α β γ ka kb kc a b x z : Int) :
    Q α β γ (p * a + x) (p * b + z) - Q (α + p * ka) (β + p * kb) (γ + p * kc) x z
      = p * (2 * α * a * x + p * α * a * a + β * (a * z + b * x) + p * β * a * b + 2 * γ * b * z + p * γ * b * b
          - ka * x * x - kb * x * z - kc * z * z) := by
  show α * (p * a + x) * (p * a + x) + β * (p * a + x) * (p * b + z) + γ * (p * b + z) * (p * b + z)
      - ((α + p * ka) * x * x + (β + p * kb) * x * z + (γ + p * kc) * z * z)
    = p * (2 * α * a * x + p * α * a * a + β * (a * z + b * x) + p * β * a * b + 2 * γ * b * z + p * γ * b * b
          - ka * x * x - kb * x * z - kc * z * z)
  lib_int

/-- p ∣ Q(pa + x, pb + z) − Q′(x, z) -/
theorem quad_cong (p α β γ ka kb kc a b x z : Int) :
    IDv p (Q α β γ (p * a + x) (p * b + z) - Q (α + p * ka) (β + p * kb) (γ + p * kc) x z) :=
  ⟨_, quad_shift p α β γ ka kb kc a b x z⟩

end QuadShift

#print axioms QuadShift.quad_shift
#print axioms QuadShift.quad_cong
