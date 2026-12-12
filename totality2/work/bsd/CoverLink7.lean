/-
  bsd/CoverLink7.lean — T39 (goal G289e-6d): a point of the 2-descent class (−1, −438) of E_42486 gives a coprime point on
  the covering C7 (none exist, bsd/Cover7None).  Class (−1, −438):  r1 : b² + c² = 194·k²,  r2 : a² + n·k² = 438·b²;
  from (b₀, c₀) = (13, 5): X₀ = 194k + 13b + 5c, Z₀ = 13c − 5b, and 438·B² − n·S² = 4·C7(X₀, −Z₀) = (388·a·X₀)²
  (the diagonal link found by tools/g289e6_c7pt.py).  Generic identities (bsd/QuartGen), numerals by rfl.
  Lean 4 core plus bsd/CircParam, bsd/QuartGen, bsd/CopReduce2, bsd/Cover7None.
-/
import bsd.CircParam
import bsd.QuartGen
import bsd.CopReduce2
import bsd.Cover7None

namespace CoverLink7
open LibGcd LibInt SqRes CopReduce CopReduce2 CircParam QuartGen

/-- symbolic outer coefficient (lib_int on large literal products is slow in the kernel) -/
theorem scale3 (c A A' B B' : Int) (hA : A = A') (hB : B = B') : c * A * B = c * A' * B' := by rw [hA, hB]

theorem eqA (X Z : Int) : ResDiv.H1 X Z = 2 * X * X + 9 * X * Z + -2 * Z * Z := by unfold ResDiv.H1; lib_int

theorem eqB (X Z : Int) : ResDiv.H2 X Z = 9 * X * X + -8 * X * Z + -9 * Z * Z := by unfold ResDiv.H2; lib_int

theorem c7_q4 (X Z : Int) :
    Q4 7884 28470 (-47304) (-28470) 7884 X Z = 438 * ResDiv.H1 X Z * ResDiv.H2 X Z :=
  calc Q4 7884 28470 (-47304) (-28470) 7884 X Z
      = Q4 (438 * 2 * 9) (438 * (2 * -8 + 9 * 9)) (438 * (2 * -9 + 9 * -8 + -2 * 9)) (438 * (9 * -9 + -2 * -8))
          (438 * -2 * -9) X Z := rfl
    _ = 438 * (2 * X * X + 9 * X * Z + -2 * Z * Z) * (9 * X * X + -8 * X * Z + -9 * Z * Z) := (q4_prod _ _ _ _ _ _ _ X Z).symm
    _ = 438 * ResDiv.H1 X Z * ResDiv.H2 X Z := scale3 438 _ _ _ _ (eqA X Z).symm (eqB X Z).symm

/-- the natural model of the class (−1, −438) is 4·C7(X, −Z) -/
theorem c7_model (X Z : Int) :
    438 * ((13 * (X * X - Z * Z) - 2 * 5 * (X * Z)) * (13 * (X * X - Z * Z) - 2 * 5 * (X * Z)))
      - 42486 * ((X * X + Z * Z) * (X * X + Z * Z))
      = 4 * Q4 7884 28470 (-47304) (-28470) 7884 X (-Z) :=
  calc _ = Q4 (438 * 13 * 13 - 42486) (-4 * 438 * 13 * 5) (438 * (4 * 5 * 5 - 2 * 13 * 13) - 2 * 42486) (4 * 438 * 13 * 5)
          (438 * 13 * 13 - 42486) X Z := q4_circ 438 42486 13 5 X Z
    _ = Q4 (4 * 7884) (4 * -28470) (4 * -47304) (4 * - -28470) (4 * 7884) X Z := rfl
    _ = 4 * Q4 7884 (-28470) (-47304) (- -28470) 7884 X Z := (q4_smul 4 _ _ _ _ _ X Z).symm
    _ = 4 * Q4 7884 28470 (-47304) (-28470) 7884 X (-Z) := by rw [q4_negZ]

/-- **Class (−1, −438) is empty.** -/
theorem link7 (a b c k : Int) (hX : 194 * k + 13 * b + 5 * c ≠ 0)
    (r1 : b * b + c * c = 194 * (k * k)) (r2 : a * a + 42486 * (k * k) = 438 * (b * b)) : False := by
  have e := circ_sq 194 438 42486 a b c k (194 * k + 13 * b + 5 * c) (13 * c - 5 * b) 13 5 rfl rfl rfl r1 r2
  rw [c7_model, sq_scale] at e
  obtain ⟨X, Z, y, u, v, huv, hy⟩ := cop_reduce2 _ _ _ _ _ _ _ _ (Or.inl hX) (cancel4 e).symm
  exact Cover7None.cover7_none X Z y u v huv (by rw [hy, c7_q4])

end CoverLink7

#print axioms CoverLink7.scale3
#print axioms CoverLink7.eqA
#print axioms CoverLink7.eqB
#print axioms CoverLink7.c7_q4
#print axioms CoverLink7.c7_model
#print axioms CoverLink7.link7
