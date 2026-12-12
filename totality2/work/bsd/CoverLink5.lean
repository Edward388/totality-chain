/-
  bsd/CoverLink5.lean — T39 (goal G289e-6d): a point of the 2-descent class (−1, −582) of E_42486 gives a coprime point on
  the covering C5 (none exist, bsd/Cover5None).  Class (−1, −582): x = −a²/k², x − n = −582·b²/k², x + n = 582·c²/k², i.e.
      r1 : b² + c² = 146·k²,   r2 : a² + n·k² = 582·b²;
  from (b₀, c₀) = (5, 11): X₀ = 146k + 5b + 11c, Z₀ = 5c − 11b, and 582·B² − n·S² = 4·C5(−X₀, Z₀) = (292·a·X₀)².
  All polynomial identities are generic (bsd/QuartGen, bsd/CircParam); numeric coefficients are matched by rfl.
  Lean 4 core plus bsd/CircParam, bsd/QuartGen, bsd/CopReduce2, bsd/Cover5None.
-/
import bsd.CircParam
import bsd.QuartGen
import bsd.CopReduce2
import bsd.Cover5None

namespace CoverLink5
open LibGcd LibInt SqRes CopReduce CopReduce2 CircParam QuartGen

/-- symbolic outer coefficient (lib_int on large literal products is slow in the kernel) -/
theorem scale3 (c A A' B B' : Int) (hA : A = A') (hB : B = B') : c * A * B = c * A' * B' := by rw [hA, hB]

theorem eqA (X Z : Int) : ResDiv.G1 X Z = 3 * X * X + -16 * X * Z + -3 * Z * Z := by unfold ResDiv.G1; lib_int

theorem eqB (X Z : Int) : ResDiv.G2 X Z = 4 * X * X + 3 * X * Z + -4 * Z * Z := by unfold ResDiv.G2; lib_int

theorem c5_q4 (X Z : Int) :
    Q4 (-6984) 32010 41904 (-32010) (-6984) X Z = -582 * ResDiv.G1 X Z * ResDiv.G2 X Z :=
  calc Q4 (-6984) 32010 41904 (-32010) (-6984) X Z
      = Q4 (-582 * 3 * 4) (-582 * (3 * 3 + -16 * 4)) (-582 * (3 * -4 + -16 * 3 + -3 * 4)) (-582 * (-16 * -4 + -3 * 3))
          (-582 * -3 * -4) X Z := rfl
    _ = -582 * (3 * X * X + -16 * X * Z + -3 * Z * Z) * (4 * X * X + 3 * X * Z + -4 * Z * Z) := (q4_prod _ _ _ _ _ _ _ X Z).symm
    _ = -582 * ResDiv.G1 X Z * ResDiv.G2 X Z := scale3 (-582) _ _ _ _ (eqA X Z).symm (eqB X Z).symm

/-- the natural model of the class (−1, −582) is 4·C5(−X, Z) -/
theorem c5_model (X Z : Int) :
    582 * ((5 * (X * X - Z * Z) - 2 * 11 * (X * Z)) * (5 * (X * X - Z * Z) - 2 * 11 * (X * Z)))
      - 42486 * ((X * X + Z * Z) * (X * X + Z * Z))
      = 4 * Q4 (-6984) 32010 41904 (-32010) (-6984) (-X) Z :=
  calc _ = Q4 (582 * 5 * 5 - 42486) (-4 * 582 * 5 * 11) (582 * (4 * 11 * 11 - 2 * 5 * 5) - 2 * 42486) (4 * 582 * 5 * 11)
          (582 * 5 * 5 - 42486) X Z := q4_circ 582 42486 5 11 X Z
    _ = Q4 (4 * -6984) (4 * -32010) (4 * 41904) (4 * - -32010) (4 * -6984) X Z := rfl
    _ = 4 * Q4 (-6984) (-32010) 41904 (- -32010) (-6984) X Z := (q4_smul 4 _ _ _ _ _ X Z).symm
    _ = 4 * Q4 (-6984) 32010 41904 (-32010) (-6984) (-X) Z := by rw [q4_negX]

/-- **Class (−1, −582) is empty.** -/
theorem link5 (a b c k : Int) (hX : 146 * k + 5 * b + 11 * c ≠ 0)
    (r1 : b * b + c * c = 146 * (k * k)) (r2 : a * a + 42486 * (k * k) = 582 * (b * b)) : False := by
  have e := circ_sq 146 582 42486 a b c k (146 * k + 5 * b + 11 * c) (5 * c - 11 * b) 5 11 rfl rfl rfl r1 r2
  rw [c5_model, sq_scale] at e
  have hne : -(146 * k + 5 * b + 11 * c) ≠ 0 := fun h0 => hX (by
    have e3 : 146 * k + 5 * b + 11 * c = -(-(146 * k + 5 * b + 11 * c)) := by lib_int
    rw [e3, h0]; rfl)
  obtain ⟨X, Z, y, u, v, huv, hy⟩ := cop_reduce2 _ _ _ _ _ _ _ _ (Or.inl hne) (cancel4 e).symm
  exact Cover5None.cover5_none X Z y u v huv (by rw [hy, c5_q4])

end CoverLink5

#print axioms CoverLink5.scale3
#print axioms CoverLink5.eqA
#print axioms CoverLink5.eqB
#print axioms CoverLink5.c5_q4
#print axioms CoverLink5.c5_model
#print axioms CoverLink5.link5
