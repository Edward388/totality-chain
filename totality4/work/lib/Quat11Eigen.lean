/-
  lib/Quat11Eigen.lean — T46 shared library (G2225, for agent1 T51/G4 (E1b → 11a)): the eigen-split of a two-class
  Brandt matrix, in general and for the level-11 order.
    For B = [[a, b], [c, d]] with equal row sums a + b = c + d = s and detailed balance m₁b = m₂c (masses m₁, m₂),
    acting on theta coefficients by t₁ = a r₁ + b r₂, t₂ = c r₁ + d r₂:
      eis_eigen     m₁t₁ + m₂t₂ = s (m₁r₁ + m₂r₂)        (the mass-weighted sum is an eigenvector, eigenvalue s = p + 1)
      cusp_eigen    t₁ − t₂ = (a − c)(r₁ − r₂)          (the difference is an eigenvector, eigenvalue a − c)
    Level 11 (m₁ = 3, m₂ = 2): B(2) = [[1,2],[3,0]], B(3) = [[2,2],[3,1]], B(5) = [[4,2],[3,3]], B(7) = [[4,4],[6,2]]
      brandt_ok     row sums p + 1 and detailed balance 3b = 2c
      trace_ap      tr B(p) = p + 1 + a_p with a_p = p + 1 − #E(𝔽_p) for the curve 11a (lib/Quat11Points)
  Lean 4 core only, no axioms.
-/
import lib.Quat11Points
import lib.IntRing

namespace LibQuat11Eigen
open LibQuat11Points

/-- **Eisenstein eigenvector**: with equal row sums s and detailed balance m₁b = m₂c, the mass-weighted sum has eigenvalue s. -/
theorem eis_eigen {a b c d s m1 m2 r1 r2 t1 t2 : Int} (hb : b = s - a) (hd : d = s - c) (hm : m1 * (s - a) = m2 * c)
    (h1 : t1 = a * r1 + b * r2) (h2 : t2 = c * r1 + d * r2) :
    m1 * t1 + m2 * t2 = s * (m1 * r1 + m2 * r2) := by
  subst h1 h2 hb hd
  have e : m1 * (a * r1 + (s - a) * r2) + m2 * (c * r1 + (s - c) * r2) =
      s * (m1 * r1 + m2 * r2) + (m2 * c - m1 * (s - a)) * (r1 - r2) := by lib_int
  rw [e, hm]; lib_int

/-- **Cusp eigenvector**: with equal row sums, t₁ − t₂ = (a − c)(r₁ − r₂). -/
theorem cusp_eigen {a b c d s r1 r2 t1 t2 : Int} (hb : b = s - a) (hd : d = s - c)
    (h1 : t1 = a * r1 + b * r2) (h2 : t2 = c * r1 + d * r2) :
    t1 - t2 = (a - c) * (r1 - r2) := by
  subst h1 h2 hb hd; lib_int

/-- a 2 × 2 Brandt matrix with its prime -/
structure B2 where
  p : Int
  a : Int
  b : Int
  c : Int
  d : Int

def bOK (B : B2) : Bool :=
  decide (B.a + B.b = B.p + 1) && decide (B.c + B.d = B.p + 1) && decide (3 * B.b = 2 * B.c)

def B2m : B2 := ⟨2, 1, 2, 3, 0⟩
def B3m : B2 := ⟨3, 2, 2, 3, 1⟩
def B5m : B2 := ⟨5, 4, 2, 3, 3⟩
def B7m : B2 := ⟨7, 4, 4, 6, 2⟩

/-- **The level-11 Brandt matrices at 2, 3, 5, 7** have row sums p + 1 and satisfy detailed balance for masses (3, 2). -/
theorem brandt_ok : bOK B2m = true ∧ bOK B3m = true ∧ bOK B5m = true ∧ bOK B7m = true := by decide

/-- **Trace formula**: tr B(p) = p + 1 + aₚ, with aₚ = p + 1 − #E(𝔽ₚ) counted on 11a, for p = 2, 3, 5, 7;
  equivalently the cusp eigenvalue a − c equals aₚ. -/
theorem trace_ap : B2m.a + B2m.d = 3 + ap 2 ∧ B3m.a + B3m.d = 4 + ap 3 ∧ B5m.a + B5m.d = 6 + ap 5 ∧
    B7m.a + B7m.d = 8 + ap 7 ∧
    B2m.a - B2m.c = ap 2 ∧ B3m.a - B3m.c = ap 3 ∧ B5m.a - B5m.c = ap 5 ∧ B7m.a - B7m.c = ap 7 := by decide

end LibQuat11Eigen

#print axioms LibQuat11Eigen.eis_eigen
#print axioms LibQuat11Eigen.cusp_eigen
#print axioms LibQuat11Eigen.brandt_ok
#print axioms LibQuat11Eigen.trace_ap
