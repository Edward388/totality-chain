/-
  lib/Quat11Hecke2.lean — T46 shared library (G2206, for agent1 T51/G4 (E1b) Brandt matrix B(2) acting on theta
  series): with r₁(n) = #{x ∈ Λ : N(x) = n} and r₂(n) = #{x ∈ J : N(x) = 2n} (J = Λ(θ + j) + 2Λ), counted from the
  proved complete lists (Quat11Enum.normL, Quat11ThetaJ.rJ; 12n < 11(K + 1)²), the Hecke relations
      T₂θ₁ = θ₁ + 2θ₂,   T₂θ₂ = 3θ₁          (T₂ r(n) = r(2n) + 2 r(n/2))
  hold coefficientwise for n = 1, …, 6 — the matrix B(2) = [[1, 2], [3, 0]] of agent1's measurement.
    c1, c2              the counts
    vals                r₁(1..6) = 4, 4, 8, 20, 16, 32;  r₂(1..6) = 0, 12, 12, 12, 12, 24
    row1, row2          the two Hecke relations for n = 1 … 6
  Lean 4 core only, decided counts, no axioms.
-/
import lib.Quat11ThetaJ

namespace LibQuat11Hecke2
open LibQuat11Enum LibQuat11ThetaJ

def c1 (n : Int) : Nat := (normL n 3).length
def c2 (n : Int) : Nat := (rJ (2 * n) 5).length

theorem vals1 : c1 1 = 4 ∧ c1 2 = 4 ∧ c1 3 = 8 ∧ c1 4 = 20 ∧ c1 5 = 16 ∧ c1 6 = 32 := by decide +kernel
theorem vals2 : c2 1 = 0 ∧ c2 2 = 12 ∧ c2 3 = 12 ∧ c2 4 = 12 ∧ c2 5 = 12 ∧ c2 6 = 24 := by decide +kernel

/-- **T₂θ₁ = θ₁ + 2θ₂** for n = 1 … 6. -/
theorem row1 :
    c1 2 = c1 1 + 2 * c2 1 ∧ c1 4 + 2 * c1 1 = c1 2 + 2 * c2 2 ∧ c1 6 = c1 3 + 2 * c2 3 ∧
    c1 8 + 2 * c1 2 = c1 4 + 2 * c2 4 ∧ c1 10 = c1 5 + 2 * c2 5 ∧ c1 12 + 2 * c1 3 = c1 6 + 2 * c2 6 := by
  decide +kernel

/-- **T₂θ₂ = 3θ₁** for n = 1 … 6. -/
theorem row2 :
    c2 2 = 3 * c1 1 ∧ c2 4 + 2 * c2 1 = 3 * c1 2 ∧ c2 6 = 3 * c1 3 ∧
    c2 8 + 2 * c2 2 = 3 * c1 4 ∧ c2 10 = 3 * c1 5 ∧ c2 12 + 2 * c2 3 = 3 * c1 6 := by
  decide +kernel

end LibQuat11Hecke2

#print axioms LibQuat11Hecke2.vals1
#print axioms LibQuat11Hecke2.vals2
#print axioms LibQuat11Hecke2.row1
#print axioms LibQuat11Hecke2.row2
