/-
  lang/BianchiD7N71_V — the kernel vectors V0..V1 of the relation matrix of BianchiD7N71 (certgen2.py);
  at the free columns [141, 144] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiD7N71

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 0, 0, 1, 1, 0, (-3 : Int), 2, (-1 : Int), 0, 2, 5, 5, 0, 0, 2, 0, 4, (-4 : Int), 0, 0, 0, 2, 6, 4, 0, 0, 1, (-2 : Int), (-2 : Int), 1, 4, 1, 1, 0, (-2 : Int), (-3 : Int), (-1 : Int), 2, 1, 0, 2, 0, 0, 2, 4, (-2 : Int), (-2 : Int), 1, 1, 2, (-1 : Int), 0, 0, 2, 0, 2, 4, 0, 2, 2, 0, (-1 : Int), 0, (-1 : Int), 0, (-2 : Int), (-1 : Int), (-2 : Int), 0, 0, 4, 0, 2, 0, 0, 1, 2, 4, 5, 2, 5, 5, 0, 0, (-4 : Int), (-1 : Int), (-2 : Int), 0, 4, (-2 : Int), 1, 1, 1, 0, (-2 : Int), 0, 0, 0, 2, 0, (-1 : Int), (-5 : Int), (-1 : Int), 1, 1, 3, 2, 0, 0, 0, 2, 0, (-2 : Int), (-2 : Int), 2, 0, 0, (-1 : Int), 1, 0, 4, 0, 3, 0, (-4 : Int), 1, 0, (-2 : Int), 0, 0, (-2 : Int), (-2 : Int), (-5 : Int), 1, 2, 6, 0, (-1 : Int), 3, 0, 0, 0]
def V1 : List Int := [0, 3, 13, (-3 : Int), 0, 1, 1, 0, 0, 5, 5, 0, (-1 : Int), (-7 : Int), (-7 : Int), 3, 0, 2, 0, 4, (-4 : Int), 0, 0, 0, 5, 3, 7, 3, 0, (-5 : Int), (-2 : Int), 1, 1, 1, 10, 10, 0, 4, 0, (-7 : Int), (-1 : Int), (-2 : Int), 0, 5, 0, 0, 5, 1, (-5 : Int), (-2 : Int), 1, 1, (-4 : Int), (-13 : Int), 0, 0, 2, 0, 5, 4, 0, (-4 : Int), (-4 : Int), 0, (-13 : Int), 0, (-10 : Int), 0, (-2 : Int), (-4 : Int), (-5 : Int), 0, (-3 : Int), 1, 0, 2, 0, 0, 4, (-4 : Int), 1, (-7 : Int), (-1 : Int), 5, 5, 0, 0, (-4 : Int), (-10 : Int), 4, 0, 4, 4, 1, 1, 4, 0, 1, 0, 0, 0, 2, 0, (-10 : Int), (-5 : Int), (-13 : Int), (-5 : Int), (-2 : Int), 0, (-4 : Int), 0, 0, 0, (-1 : Int), 0, (-5 : Int), (-2 : Int), 2, (-3 : Int), 0, 5, 10, 0, 4, 0, 0, 0, (-4 : Int), 1, 0, (-2 : Int), 0, (-3 : Int), (-2 : Int), 1, (-5 : Int), 7, 11, 3, 0, (-1 : Int), 0, 0, (-3 : Int), 3]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 141 = 3 := rfl
theorem free0_1 : ColCert4.nthZ V0 144 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 141 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 144 = 3 := rfl

end BianchiD7N71
