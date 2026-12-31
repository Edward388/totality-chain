/-
  lib/PolyNDemo.lean — T46 shared library (G1918–G1919): examples and a size test for the n-variable normal form.
    pairs4     Σ_{i<j≤3} (x_i − x_j)² = 4 Σ x_i² − (Σ x_i)²                          (identity, `decide +kernel`)
    big9       (Σ_{i<j≤8} (x_i − x_j)²)² = (9 Σ x_i² − (Σ x_i)²)²   (9 variables, degree 4, 495 monomials; Mac ~6 s)
    handel_demo  g ≥ d₁, g ≥ d₂, d ≥ 0 ⇒ d₁d₂ ≤ g²   (g² − d₁d₂ = g(g − d₁) + d₁(g − d₂))
  Lean 4 core only, no axioms.
-/
import lib.PolyNFast

namespace LibPolyNDemo
open DetChain LibRing YMChain LibPolyN LibPolyNFast

def pairsL : PEN := (.add (.add (.add (.add (.add (.pow (.add (.v 0) (.neg (.v 1))) 2) (.pow (.add (.v 0) (.neg (.v 2))) 2)) (.pow (.add (.v 0) (.neg (.v 3))) 2)) (.pow (.add (.v 1) (.neg (.v 2))) 2)) (.pow (.add (.v 1) (.neg (.v 3))) 2)) (.pow (.add (.v 2) (.neg (.v 3))) 2))
def pairsR : PEN := (.add (.mul (.c (4)) (.add (.add (.add (.pow (.v 0) 2) (.pow (.v 1) 2)) (.pow (.v 2) 2)) (.pow (.v 3) 2))) (.neg (.pow (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) 2)))
def bigL : PEN := (.pow (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.pow (.add (.v 0) (.neg (.v 1))) 2) (.pow (.add (.v 0) (.neg (.v 2))) 2)) (.pow (.add (.v 0) (.neg (.v 3))) 2)) (.pow (.add (.v 0) (.neg (.v 4))) 2)) (.pow (.add (.v 0) (.neg (.v 5))) 2)) (.pow (.add (.v 0) (.neg (.v 6))) 2)) (.pow (.add (.v 0) (.neg (.v 7))) 2)) (.pow (.add (.v 0) (.neg (.v 8))) 2)) (.pow (.add (.v 1) (.neg (.v 2))) 2)) (.pow (.add (.v 1) (.neg (.v 3))) 2)) (.pow (.add (.v 1) (.neg (.v 4))) 2)) (.pow (.add (.v 1) (.neg (.v 5))) 2)) (.pow (.add (.v 1) (.neg (.v 6))) 2)) (.pow (.add (.v 1) (.neg (.v 7))) 2)) (.pow (.add (.v 1) (.neg (.v 8))) 2)) (.pow (.add (.v 2) (.neg (.v 3))) 2)) (.pow (.add (.v 2) (.neg (.v 4))) 2)) (.pow (.add (.v 2) (.neg (.v 5))) 2)) (.pow (.add (.v 2) (.neg (.v 6))) 2)) (.pow (.add (.v 2) (.neg (.v 7))) 2)) (.pow (.add (.v 2) (.neg (.v 8))) 2)) (.pow (.add (.v 3) (.neg (.v 4))) 2)) (.pow (.add (.v 3) (.neg (.v 5))) 2)) (.pow (.add (.v 3) (.neg (.v 6))) 2)) (.pow (.add (.v 3) (.neg (.v 7))) 2)) (.pow (.add (.v 3) (.neg (.v 8))) 2)) (.pow (.add (.v 4) (.neg (.v 5))) 2)) (.pow (.add (.v 4) (.neg (.v 6))) 2)) (.pow (.add (.v 4) (.neg (.v 7))) 2)) (.pow (.add (.v 4) (.neg (.v 8))) 2)) (.pow (.add (.v 5) (.neg (.v 6))) 2)) (.pow (.add (.v 5) (.neg (.v 7))) 2)) (.pow (.add (.v 5) (.neg (.v 8))) 2)) (.pow (.add (.v 6) (.neg (.v 7))) 2)) (.pow (.add (.v 6) (.neg (.v 8))) 2)) (.pow (.add (.v 7) (.neg (.v 8))) 2)) 2)
def bigR : PEN := (.pow (.add (.mul (.c (9)) (.add (.add (.add (.add (.add (.add (.add (.add (.pow (.v 0) 2) (.pow (.v 1) 2)) (.pow (.v 2) 2)) (.pow (.v 3) 2)) (.pow (.v 4) 2)) (.pow (.v 5) 2)) (.pow (.v 6) 2)) (.pow (.v 7) 2)) (.pow (.v 8) 2))) (.neg (.pow (.add (.add (.add (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.v 7)) (.v 8)) 2))) 2)

theorem pairs_ok : identF pairsL pairsR = true := by decide +kernel
theorem big_ok : identF bigL bigR = true := by decide +kernel

/-- **Σ_{i<j≤3} (x_i − x_j)² = 4 Σ x_i² − (Σ x_i)²** in every commutative ring. -/
theorem pairs4 {R : Type} (K : CRing R) (env : List R) : evalEN K env pairsL = evalEN K env pairsR :=
  identF_sound K _ _ pairs_ok env

/-- **(Σ_{i<j≤8} (x_i − x_j)²)² = (9 Σ x_i² − (Σ x_i)²)²** in every commutative ring. -/
theorem big9 {R : Type} (K : CRing R) (env : List R) : evalEN K env bigL = evalEN K env bigR :=
  identF_sound K _ _ big_ok env

/-- g² − d₁d₂ with g = x₀, d₁ = x₁, d₂ = x₂ -/
def hP : PEN := .add (.pow (.v 0) 2) (.neg (.mul (.v 1) (.v 2)))
def hG : List PEN := [.add (.v 0) (.neg (.v 1)), .add (.v 0) (.neg (.v 2)), .v 0, .v 1]

theorem handel_ok : handelF hP hG [(1, [1, 0, 1, 0]), (1, [0, 1, 0, 1])] = true := by decide +kernel

/-- **Example (Handelman, n variables): 0 ≤ x₀² − x₁x₂ when x ≥ 0, x₀ ≥ x₁, x₀ ≥ x₂.** -/
theorem handel_demo {R : Type} (K : CRing R) (O : ORing K) (env : List R) (henv : EnvNN K O env)
    (hg : GensNNN K O env hG) : O.le K.zero (evalEN K env hP) :=
  handelF_sound K O hP hG _ handel_ok env henv hg

end LibPolyNDemo

#print axioms LibPolyNDemo.pairs4
#print axioms LibPolyNDemo.big9
#print axioms LibPolyNDemo.handel_demo

#print axioms LibPolyNDemo.pairs_ok
#print axioms LibPolyNDemo.big_ok
#print axioms LibPolyNDemo.handel_ok
