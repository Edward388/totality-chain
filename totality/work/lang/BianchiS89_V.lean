/-
  lang/BianchiS89_V — the kernel vectors V0..V1 of the relation matrix of BianchiS89 (certgen2.py);
  at the free columns [177, 180] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiS89

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 0, 0, 0, (-3 : Int), 2, (-2 : Int), (-1 : Int), 0, 5, (-2 : Int), (-3 : Int), 0, 0, 0, 5, (-4 : Int), 0, (-4 : Int), 0, 0, 0, (-3 : Int), 0, 0, (-5 : Int), (-1 : Int), (-2 : Int), (-2 : Int), 0, 0, (-5 : Int), 0, 0, 2, 0, 0, (-2 : Int), 3, 2, 1, 1, 0, 0, (-2 : Int), (-4 : Int), (-1 : Int), 0, 2, (-1 : Int), 5, 0, 0, 0, 1, 4, (-2 : Int), 1, 1, 0, (-5 : Int), (-2 : Int), 1, 0, 0, 2, 2, 0, 0, 2, (-4 : Int), 0, (-3 : Int), 0, 0, (-3 : Int), 2, 3, 1, 3, 0, 0, (-1 : Int), 0, 3, 0, 4, (-2 : Int), (-2 : Int), 2, 0, 5, 0, 0, 3, 0, 0, 0, 0, 3, 3, 0, 3, 1, 0, 2, 2, 0, (-2 : Int), 0, 0, 0, 5, 6, 0, 4, 5, 2, 1, 1, 4, 2, 4, 0, 3, 0, (-5 : Int), 3, 3, (-2 : Int), 2, (-3 : Int), (-2 : Int), 0, 0, 5, 0, 0, 2, 0, 0, 0, (-1 : Int), 0, 2, 0, 2, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 4, 0, 3, 0, (-3 : Int), 0, 0, 2, 2, (-1 : Int), 5, 3, 4, 2, 4, 2, 0, (-2 : Int), 3, 0, 0, 0]
def V1 : List Int := [0, 3, 13, (-3 : Int), 0, 0, 0, 5, (-8 : Int), (-13 : Int), 6, 5, (-2 : Int), (-3 : Int), 0, 0, 0, 5, (-4 : Int), 0, (-4 : Int), 0, 0, 0, (-3 : Int), 0, 0, (-5 : Int), (-13 : Int), (-2 : Int), (-2 : Int), 0, 0, 1, 0, 0, (-1 : Int), 0, 0, (-11 : Int), (-6 : Int), 8, 1, 1, 0, 0, 1, (-4 : Int), 2, 0, (-1 : Int), 2, 8, 3, 0, (-6 : Int), (-2 : Int), 1, (-5 : Int), 1, 1, 0, (-5 : Int), (-5 : Int), (-2 : Int), 0, 3, 2, 2, 0, 0, (-7 : Int), (-7 : Int), 0, (-3 : Int), 0, 0, (-3 : Int), 2, 3, 1, (-6 : Int), 0, 0, (-13 : Int), 0, 3, 0, 4, (-5 : Int), (-5 : Int), 5, 0, 5, 0, 0, 3, 0, 0, 0, 0, 3, 3, 0, 3, 1, 6, 2, 2, 0, 7, (-3 : Int), 0, 0, 5, 6, 0, 7, 5, 5, 1, 1, 7, 8, 1, (-3 : Int), (-6 : Int), (-9 : Int), (-5 : Int), (-6 : Int), (-6 : Int), 1, 8, 0, (-8 : Int), (-3 : Int), 0, 5, 0, 0, 8, (-6 : Int), (-3 : Int), 0, (-13 : Int), 0, 2, 0, (-7 : Int), 0, 5, 0, 0, 0, 3, 0, 0, 4, 0, 4, 0, 0, 0, (-3 : Int), 0, 0, 2, 8, 2, (-1 : Int), (-6 : Int), (-8 : Int), 8, 7, 2, 0, (-5 : Int), 0, 0, (-3 : Int), 3]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 177 = 3 := rfl
theorem free0_1 : ColCert4.nthZ V0 180 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 177 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 180 = 3 := rfl

end BianchiS89
