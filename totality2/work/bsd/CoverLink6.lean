/-
  bsd/CoverLink6.lean — T39 (goal G289e-6d): a point of the 2-descent class (−1, −6) of E_42486 gives a coprime point on
  the covering C6 : y² = −24·K1·K2 (none exist, bsd/Cover6None).  Class (−1, −6):
      r1 : b² + c² = 14162·k²,   r2 : a² + n·k² = 6·b²;
  from (b₀, c₀) = (1, 119): X₀ = 14162k + b + 119c, Z₀ = c − 119b, and 6·B² − n·S² = −24·K1(X₀, Z₀)·K2(X₀, Z₀) = (28324·a·X₀)².
  Generic identities (bsd/QuartGen, bsd/CircParam), numerals by rfl.
  Lean 4 core plus bsd/CircParam, bsd/QuartGen, bsd/CopReduce2, bsd/Cover6None.
-/
import bsd.CircParam
import bsd.QuartGen
import bsd.CopReduce2
import bsd.Cover6None

namespace CoverLink6
open LibGcd LibInt SqRes CopReduce CopReduce2 CircParam QuartGen

/-- symbolic outer coefficient (lib_int on large literal products is slow in the kernel) -/
theorem scale3 (c A A' B B' : Int) (hA : A = A') (hB : B = B') : c * A * B = c * A' * B' := by rw [hA, hB]

theorem eqA (X Z : Int) : Cover6None.K1 X Z = 30 * X * X + -59 * X * Z + -30 * Z * Z := by unfold Cover6None.K1; lib_int

theorem eqB (X Z : Int) : Cover6None.K2 X Z = 59 * X * X + 120 * X * Z + -59 * Z * Z := Cover6None.k2_form X Z

theorem c6_q4 (X Z : Int) :
    Q4 (-42480) (-2856) 254880 2856 (-42480) X Z = -24 * Cover6None.K1 X Z * Cover6None.K2 X Z :=
  calc Q4 (-42480) (-2856) 254880 2856 (-42480) X Z
      = Q4 (-24 * 30 * 59) (-24 * (30 * 120 + -59 * 59)) (-24 * (30 * -59 + -59 * 120 + -30 * 59))
          (-24 * (-59 * -59 + -30 * 120)) (-24 * -30 * -59) X Z := rfl
    _ = -24 * (30 * X * X + -59 * X * Z + -30 * Z * Z) * (59 * X * X + 120 * X * Z + -59 * Z * Z) :=
        (q4_prod _ _ _ _ _ _ _ X Z).symm
    _ = -24 * Cover6None.K1 X Z * Cover6None.K2 X Z := scale3 (-24) _ _ _ _ (eqA X Z).symm (eqB X Z).symm

/-- the natural model of the class (−1, −6) is C6 itself -/
theorem c6_model (X Z : Int) :
    6 * ((1 * (X * X - Z * Z) - 2 * 119 * (X * Z)) * (1 * (X * X - Z * Z) - 2 * 119 * (X * Z)))
      - 42486 * ((X * X + Z * Z) * (X * X + Z * Z))
      = Q4 (-42480) (-2856) 254880 2856 (-42480) X Z :=
  calc _ = Q4 (6 * 1 * 1 - 42486) (-4 * 6 * 1 * 119) (6 * (4 * 119 * 119 - 2 * 1 * 1) - 2 * 42486) (4 * 6 * 1 * 119)
          (6 * 1 * 1 - 42486) X Z := q4_circ 6 42486 1 119 X Z
    _ = Q4 (-42480) (-2856) 254880 2856 (-42480) X Z := rfl

/-- **Class (−1, −6) is empty.** -/
theorem link6 (a b c k : Int) (hX : 14162 * k + 1 * b + 119 * c ≠ 0)
    (r1 : b * b + c * c = 14162 * (k * k)) (r2 : a * a + 42486 * (k * k) = 6 * (b * b)) : False := by
  have e := circ_sq 14162 6 42486 a b c k (14162 * k + 1 * b + 119 * c) (1 * c - 119 * b) 1 119 rfl rfl rfl r1 r2
  rw [c6_model] at e
  obtain ⟨X, Z, y, u, v, huv, hy⟩ := cop_reduce2 _ _ _ _ _ _ _ _ (Or.inl hX) e.symm
  exact Cover6None.cover6_none X Z y u v huv (by rw [hy, c6_q4])

end CoverLink6

#print axioms CoverLink6.scale3
#print axioms CoverLink6.eqA
#print axioms CoverLink6.eqB
#print axioms CoverLink6.c6_q4
#print axioms CoverLink6.c6_model
#print axioms CoverLink6.link6
