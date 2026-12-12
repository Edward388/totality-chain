/-
  lib/Quat11Hecke3.lean — T46 shared library (G2207, G2208, for agent1 T51/G4 (E1b): the Brandt module of level 11
  and the newform of the curve 11a).  With r₁, r₂ the theta coefficients of the two classes (lib/Quat11Hecke2):
    row1_3, row2_3      T₃θ₁ = 2θ₁ + 2θ₂,  T₃θ₂ = 3θ₁ + θ₂  for n = 1 … 4   (B(3) = [[2, 2], [3, 1]])
    newform             (r₁(n) − r₂(n)) / 4 = 1, −2, −1, 2, 1, 2, −2, 0, −2, −2  for n = 1 … 10:
                        θ₁ − θ₂ = 4 (q − 2q² − q³ + 2q⁴ + q⁵ + 2q⁶ − 2q⁷ − 2q⁹ − 2q¹⁰ + …), the T₂-eigenvalue −2
                        and T₃-eigenvalue −1 eigenform — the weight-2 newform of level 11 (elliptic curve 11a).
  Lean 4 core only, decided counts, no axioms.
-/
import lib.Quat11Hecke2

namespace LibQuat11Hecke3
open LibQuat11Enum LibQuat11ThetaJ LibQuat11Hecke2

/-- **T₃θ₁ = 2θ₁ + 2θ₂** for n = 1 … 4. -/
theorem row1_3 :
    c1 3 = 2 * c1 1 + 2 * c2 1 ∧ c1 6 = 2 * c1 2 + 2 * c2 2 ∧ c1 9 + 3 * c1 1 = 2 * c1 3 + 2 * c2 3 ∧
    c1 12 = 2 * c1 4 + 2 * c2 4 := by
  decide +kernel

/-- **T₃θ₂ = 3θ₁ + θ₂** for n = 1 … 4. -/
theorem row2_3 :
    c2 3 = 3 * c1 1 + c2 1 ∧ c2 6 = 3 * c1 2 + c2 2 ∧ c2 9 + 3 * c2 1 = 3 * c1 3 + c2 3 ∧
    c2 12 = 3 * c1 4 + c2 4 := by
  decide +kernel

/-- the first ten coefficients of the newform of level 11 -/
def a11 : List Int := [1, -2, -1, 2, 1, 2, -2, 0, -2, -2]

def diffs : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map fun n => ((c1 n : Nat) : Int) - ((c2 n : Nat) : Int)

/-- **θ₁ − θ₂ = 4 Σ aₙ qⁿ** with the coefficients of 11a, for n = 1 … 10. -/
theorem newform : diffs = a11.map (fun a => 4 * a) := by decide +kernel

end LibQuat11Hecke3

#print axioms LibQuat11Hecke3.row1_3
#print axioms LibQuat11Hecke3.row2_3
#print axioms LibQuat11Hecke3.newform
