/-
  lib/Descent5.lean — T46 shared library (G2126): the 4-descent chain (ConicQuartic → factorization → ResBound →
  QuarticSplit) on one concrete 2-covering of the congruent number curve n = 5, in agent2's form
      d₁U² − nT² = d₂V²,  d₁d₂(d₁U² + nT²) = W²,   (d₁, d₂) = (−5, −2),  point P = (1, 3, 5), W = 20.
    pts          P and P₀ = (3, 1, 5) on the conic −5U² − 5T² + 2V² = 0; P on the second quadric
    quartic      to_quartic_gen at λ = 1 (P' = (−2, 2, 0)): (μW)² = −50φ_u² + 50φ_t², μ = −40, φ = (−40, −120)
    phi_forms    on P' = (s, r, 0): φ_u = 5(3s² + 2sr − 3r²), φ_t = 5(−s² + 6sr + r²)  (identities in s, r)
    factor       −50φ_u² + 50φ_t² = 10000·h₁h₂, h₁ = −s² + sr + r², h₂ = s² + 4sr − r²
                 (via factor_core with small coefficients and scale with a symbolic T = 5)
    res_val      Res(h₁, h₂) = −25, so a common divisor of h₁(s, r), h₂(s, r) at primitive (s, r) divides 25
    split        at (s, r) = (−1, 1): h₁h₂ = 4 = 1·2², and QuarticSplit.split_gen gives the trivial class (e, f) = (1, 1)
  Lean 4 core only, no axioms.
-/
import lib.ConicQuartic
import lib.ResBound
import lib.QuarticSplit

namespace LibDescent5
open LibConicParam LibConicQuartic LibResBound

theorem pts : Q LibInt.intR (-5) (-5) 2 1 3 5 = 0 ∧ Q LibInt.intR (-5) (-5) 2 3 1 5 = 0 ∧
    (-5 : Int) * (-2) * ((-5) * (1 * 1) + 5 * (3 * 3)) = 20 * 20 := by decide +kernel

theorem quartic :
    phiP LibInt.intR (-5) (-5) 2 3 1 5 1 3 5 1 3 1 = -40 ∧ phiP LibInt.intR (-5) (-5) 2 3 1 5 1 3 5 1 1 3 = -120 ∧
    (-2) * (B LibInt.intR (-5) (-5) 2 3 1 5 1 3 5) = -40 ∧
    ((-40 : Int) * 20) * ((-40) * 20) = (-50) * ((-40) * (-40)) + 50 * ((-120) * (-120)) := by decide +kernel

theorem phi_u (s r : Int) :
    phc LibInt.intR (Q LibInt.intR (-5) (-5) 2 s r 0) (B LibInt.intR (-5) (-5) 2 3 1 5 s r 0) 3 s
      = 5 * (3 * s * s + 2 * s * r - 3 * r * r) := by
  show (-5 * (s * s) + -5 * (r * r) + 2 * (0 * 0)) * 3 + -((-5 * (3 * s) + -5 * (1 * r) + 2 * (5 * 0)
      + (-5 * (3 * s) + -5 * (1 * r) + 2 * (5 * 0))) * s) = _
  lib_int

theorem phi_t (s r : Int) :
    phc LibInt.intR (Q LibInt.intR (-5) (-5) 2 s r 0) (B LibInt.intR (-5) (-5) 2 3 1 5 s r 0) 1 r
      = 5 * (-s * s + 6 * s * r + r * r) := by
  show (-5 * (s * s) + -5 * (r * r) + 2 * (0 * 0)) * 1 + -((-5 * (3 * s) + -5 * (1 * r) + 2 * (5 * 0)
      + (-5 * (3 * s) + -5 * (1 * r) + 2 * (5 * 0))) * r) = _
  lib_int

/-- the core identity with small coefficients: −2a² + 2b² = 16·h₁h₂ for φ_u = 5a, φ_t = 5b -/
theorem factor_core (s r : Int) :
    -2 * ((3 * s * s + 2 * s * r - 3 * r * r) * (3 * s * s + 2 * s * r - 3 * r * r))
      + 2 * ((-s * s + 6 * s * r + r * r) * (-s * s + 6 * s * r + r * r))
      = 16 * (g (-1) 1 1 s r * g 1 4 (-1) s r) := by
  unfold g; lib_int

/-- scaling by a symbolic T (so no large numerals reach the normalizer) -/
theorem scale (T X Y Z : Int) (h : -2 * (X * X) + 2 * (Y * Y) = 16 * Z) :
    -(2 * T * T) * ((T * X) * (T * X)) + 2 * T * T * ((T * Y) * (T * Y)) = 16 * (T * T * T * T) * Z := by
  have e : -(2 * T * T) * ((T * X) * (T * X)) + 2 * T * T * ((T * Y) * (T * Y))
      = (T * T * T * T) * (-2 * (X * X) + 2 * (Y * Y)) := by lib_int
  rw [e, h]; lib_int

/-- the quartic factors: −50φ_u² + 50φ_t² = 10000·h₁h₂ (T = 5) -/
theorem factor (s r : Int) :
    -(2 * 5 * 5) * ((5 * (3 * s * s + 2 * s * r - 3 * r * r)) * (5 * (3 * s * s + 2 * s * r - 3 * r * r)))
      + 2 * 5 * 5 * ((5 * (-s * s + 6 * s * r + r * r)) * (5 * (-s * s + 6 * s * r + r * r)))
      = 16 * (5 * 5 * 5 * 5) * (g (-1) 1 1 s r * g 1 4 (-1) s r) :=
  scale 5 _ _ _ (factor_core s r)

theorem res_val : Res (-1) 1 1 1 4 (-1) = -25 := by decide +kernel

/-- common divisors of h₁(s, r), h₂(s, r) at primitive (s, r) divide 25 -/
theorem common_dvd (s r u v m k1 k2 : Int) (huv : u * s + v * r = 1)
    (h1 : g (-1) 1 1 s r = m * k1) (h2 : g 1 4 (-1) s r = m * k2) : ∃ t, (-25 : Int) = m * t := by
  have := res_dvd (-1) 1 1 1 4 (-1) s r u v m k1 k2 huv h1 h2
  rw [res_val] at this; exact this

theorem split_at : g (-1) 1 1 (-1) 1 = -1 ∧ g 1 4 (-1) (-1) 1 = -4 := by decide +kernel

theorem split : ∃ k e f X Y, 1 = k * k * (e * f) ∧ 1 = 1 * (e * (X * X)) ∧ 4 = 1 * (f * (Y * Y)) :=
  LibQuarticSplit.split_gen 1 4 1 2 1 1 4 (by decide) (by decide) rfl rfl
    (fun c h1 _ => LibGcd.dvd_one' h1) rfl

end LibDescent5

#print axioms LibDescent5.pts
#print axioms LibDescent5.quartic
#print axioms LibDescent5.phi_u
#print axioms LibDescent5.phi_t
#print axioms LibDescent5.factor_core
#print axioms LibDescent5.scale
#print axioms LibDescent5.factor
#print axioms LibDescent5.res_val
#print axioms LibDescent5.common_dvd
#print axioms LibDescent5.split_at
#print axioms LibDescent5.split
