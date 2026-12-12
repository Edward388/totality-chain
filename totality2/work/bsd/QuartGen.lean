/-
  bsd/QuartGen.lean — T39 (goal G289e-6d): generic identities for binary quartics with symbolic coefficients (so lib_int
  never meets large numerals; the numeric instances are matched by rfl).
    q4_negX       Q4(a, b, c, d, e)(−X, Z) = Q4(a, −b, c, −d, e)(X, Z)
    q4_negZ       Q4(a, b, c, d, e)(X, −Z) = Q4(a, −b, c, −d, e)(X, Z)
    q4_smul       k·Q4(a, b, c, d, e)(X, Z) = Q4(ka, kb, kc, kd, ke)(X, Z)
    q4_circ       D·(b₀(X² − Z²) − 2c₀XZ)² − N(X² + Z²)² = Q4(Db₀² − N, −4Db₀c₀, D(4c₀² − 2b₀²) − 2N, 4Db₀c₀, Db₀² − N)(X, Z)
    q4_prod       k·(αX² + βXZ + γZ²)(δX² + εXZ + ζZ²) = Q4(kαδ, k(αε + βδ), k(αζ + βε + γδ), k(βζ + γε), kγζ)(X, Z)
    sq_scale      (2·m·a·X)² = 4·(m·a·X)²
  Lean 4 core plus bsd/CopReduce (Q4).
-/
import bsd.CopReduce

namespace QuartGen
open LibInt CopReduce

theorem q4_negX (a b c d e X Z : Int) : Q4 a b c d e (-X) Z = Q4 a (-b) c (-d) e X Z := by unfold Q4; lib_int
theorem q4_negZ (a b c d e X Z : Int) : Q4 a b c d e X (-Z) = Q4 a (-b) c (-d) e X Z := by unfold Q4; lib_int
theorem q4_smul (k a b c d e X Z : Int) : k * Q4 a b c d e X Z = Q4 (k * a) (k * b) (k * c) (k * d) (k * e) X Z := by
  unfold Q4; lib_int

theorem q4_circ (D N b0 c0 X Z : Int) :
    D * ((b0 * (X * X - Z * Z) - 2 * c0 * (X * Z)) * (b0 * (X * X - Z * Z) - 2 * c0 * (X * Z)))
      - N * ((X * X + Z * Z) * (X * X + Z * Z))
      = Q4 (D * b0 * b0 - N) (-4 * D * b0 * c0) (D * (4 * c0 * c0 - 2 * b0 * b0) - 2 * N) (4 * D * b0 * c0)
          (D * b0 * b0 - N) X Z := by
  unfold Q4; lib_int

theorem q4_prod (k α β γ δ ε ζ X Z : Int) :
    k * (α * X * X + β * X * Z + γ * Z * Z) * (δ * X * X + ε * X * Z + ζ * Z * Z)
      = Q4 (k * α * δ) (k * (α * ε + β * δ)) (k * (α * ζ + β * ε + γ * δ)) (k * (β * ζ + γ * ε)) (k * γ * ζ) X Z := by
  unfold Q4; lib_int

theorem sq_scale (m a X : Int) : (2 * m * a * X) * (2 * m * a * X) = 4 * ((m * a * X) * (m * a * X)) := by lib_int

/-- linear times quadratic, plus linear times quadratic, as a binary cubic -/
theorem cub_lin (p q a b c r s d e f X Z : Int) :
    (p * X + q * Z) * (a * X * X + b * X * Z + c * Z * Z) + (r * X + s * Z) * (d * X * X + e * X * Z + f * Z * Z)
      = (p * a + r * d) * (X * X * X) + (p * b + q * a + r * e + s * d) * (X * X * Z)
        + (p * c + q * b + r * f + s * e) * (X * Z * Z) + (q * c + s * f) * (Z * Z * Z) := by lib_int

end QuartGen

#print axioms QuartGen.q4_negX
#print axioms QuartGen.q4_negZ
#print axioms QuartGen.q4_smul
#print axioms QuartGen.q4_circ
#print axioms QuartGen.q4_prod
#print axioms QuartGen.sq_scale
#print axioms QuartGen.cub_lin
