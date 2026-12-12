/-
  bsd/CircParam.lean — T39 (goal G289e-6d): the rational parametrization of the circle b² + c² = m·k² from a point
  (b₀, c₀), b₀² + c₀² = m:  X₀ = m·k + b₀·b + c₀·c,  Z₀ = b₀·c − c₀·b.
    circ_S     X₀² + Z₀² = 2mk·X₀ + m·r₁ + (b₀² + c₀² − m)(b² + c²)              (r₁ = b² + c² − m·k²)
    circ_B     b₀(X₀² − Z₀²) − 2c₀X₀Z₀ = 2mb·X₀ − m·b₀·r₁ + (b₀² + c₀² − m)(2mkb + b₀(b² − c²) + 2c₀bc)
    circ_sq    r₁ = 0, a² + N·k² = D·b²  ⇒  D·B² − N·S² = (2m·a·X₀)²
  Lean 4 core plus lib/IntRing.
-/
import lib.IntRing

namespace CircParam
open LibInt

theorem circ_S (m b0 c0 b c k : Int) :
    (m * k + b0 * b + c0 * c) * (m * k + b0 * b + c0 * c) + (b0 * c - c0 * b) * (b0 * c - c0 * b)
      = 2 * m * k * (m * k + b0 * b + c0 * c) + m * (b * b + c * c - m * (k * k))
        + (b0 * b0 + c0 * c0 - m) * (b * b + c * c) := by
  lib_int

theorem circ_B (m b0 c0 b c k : Int) :
    b0 * ((m * k + b0 * b + c0 * c) * (m * k + b0 * b + c0 * c) - (b0 * c - c0 * b) * (b0 * c - c0 * b))
      - 2 * c0 * ((m * k + b0 * b + c0 * c) * (b0 * c - c0 * b))
      = 2 * m * b * (m * k + b0 * b + c0 * c) - m * b0 * (b * b + c * c - m * (k * k))
        + (b0 * b0 + c0 * c0 - m) * (2 * m * k * b + b0 * (b * b - c * c) + 2 * c0 * (b * c)) := by
  lib_int

theorem circ_sq (m D N a b c k X0 Z0 b0 c0 : Int) (hX : X0 = m * k + b0 * b + c0 * c) (hZ : Z0 = b0 * c - c0 * b)
    (hm : b0 * b0 + c0 * c0 - m = 0) (r1 : b * b + c * c = m * (k * k)) (r2 : a * a + N * (k * k) = D * (b * b)) :
    D * ((b0 * (X0 * X0 - Z0 * Z0) - 2 * c0 * (X0 * Z0)) * (b0 * (X0 * X0 - Z0 * Z0) - 2 * c0 * (X0 * Z0)))
      - N * ((X0 * X0 + Z0 * Z0) * (X0 * X0 + Z0 * Z0)) = (2 * m * a * X0) * (2 * m * a * X0) := by
  have z1 : b * b + c * c - m * (k * k) = 0 := by rw [r1]; lib_int
  have hS : X0 * X0 + Z0 * Z0 = 2 * m * k * X0 := by
    rw [hX, hZ, circ_S m b0 c0 b c k, z1, hm]; lib_int
  have hB : b0 * (X0 * X0 - Z0 * Z0) - 2 * c0 * (X0 * Z0) = 2 * m * b * X0 := by
    rw [hX, hZ, circ_B m b0 c0 b c k, z1, hm]; lib_int
  rw [hS, hB]
  have e : D * (2 * m * b * X0 * (2 * m * b * X0)) - N * (2 * m * k * X0 * (2 * m * k * X0))
      = (2 * m * X0) * (2 * m * X0) * (D * (b * b) - N * (k * k)) := by lib_int
  rw [e, ← r2]; lib_int

end CircParam

#print axioms CircParam.circ_S
#print axioms CircParam.circ_B
#print axioms CircParam.circ_sq
