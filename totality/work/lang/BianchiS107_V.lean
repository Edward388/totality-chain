/-
  lang/BianchiS107_V — the kernel vectors V0..V1 of the relation matrix of BianchiS107 (certgen2.py);
  at the free columns [209, 216] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiS107

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 0, 0, 0, (-1 : Int), 1, 1, 2, 2, 3, 0, 6, 0, 4, 4, 0, 1, 0, (-4 : Int), (-4 : Int), 0, 0, (-4 : Int), 1, 0, 4, 0, 4, 4, 1, (-6 : Int), (-1 : Int), 0, 0, (-4 : Int), 0, 6, 7, 7, 0, 0, (-1 : Int), 2, 0, 4, 4, 0, 6, 0, (-1 : Int), 0, 0, (-1 : Int), (-1 : Int), 1, 0, (-1 : Int), 3, 0, 0, 0, 0, 0, 0, (-2 : Int), 4, (-2 : Int), (-1 : Int), 1, 0, (-1 : Int), 0, 0, 2, 2, (-1 : Int), 0, 0, 1, 1, 1, 2, 2, 2, 0, (-6 : Int), 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, (-1 : Int), (-1 : Int), (-1 : Int), 0, (-1 : Int), 3, 0, 2, 1, (-4 : Int), 0, 0, 4, 0, 0, 3, 4, (-4 : Int), (-4 : Int), 0, 0, 0, 6, (-3 : Int), (-1 : Int), 1, 0, 0, 0, 1, 3, 4, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, (-4 : Int), 2, 0, 0, (-1 : Int), 0, 0, 1, 1, (-1 : Int), (-4 : Int), (-1 : Int), 1, 0, 4, 0, 0, 0, 0, (-4 : Int), (-2 : Int), (-2 : Int), 0, 0, 1, 1, 1, 7, 0, 0, 3, 4, 0, 2, (-1 : Int), 2, 2, (-4 : Int), 0, (-1 : Int), (-4 : Int), 0, 0, 4, 3, 3, 0, (-1 : Int), 0, 4, 2, 6, (-1 : Int), 3, 3, (-4 : Int), 0, 0, 0, 0, (-2 : Int), (-3 : Int), 0, 1, 0, 0, 0, 0, 0, 0, 0]
def V1 : List Int := [0, 7, 5, (-7 : Int), 0, 0, 0, 6, 0, 2, 2, 10, 0, 13, 1, 11, 9, 0, 1, (-5 : Int), (-11 : Int), (-11 : Int), 0, 0, (-11 : Int), (-5 : Int), 0, 12, 5, 13, 9, 1, (-14 : Int), (-1 : Int), 0, 1, (-8 : Int), 0, 14, 14, 14, 7, 5, (-1 : Int), 3, 0, 12, 12, 0, 14, 0, 1, 0, 0, 0, (-5 : Int), 2, 0, (-6 : Int), 6, 0, (-3 : Int), 0, 0, 0, 0, (-2 : Int), 11, (-3 : Int), 5, (-5 : Int), 0, (-1 : Int), 0, 0, 1, 1, (-1 : Int), 0, (-3 : Int), 3, 2, 3, 4, 2, 2, 0, (-14 : Int), (-3 : Int), 0, 9, 0, 8, (-3 : Int), 0, 0, 0, 5, 5, 9, 0, 7, 5, (-6 : Int), (-6 : Int), 0, (-6 : Int), 6, (-7 : Int), 1, (-5 : Int), (-9 : Int), 0, 0, 8, 0, 3, 11, 12, (-9 : Int), (-8 : Int), 0, 0, 1, 14, (-10 : Int), (-6 : Int), 6, 0, 3, 0, 1, 11, 13, 0, 6, 0, 0, 8, 6, 5, 5, 3, (-7 : Int), (-5 : Int), 0, (-11 : Int), 2, 0, 0, (-5 : Int), 0, 0, 3, 3, (-6 : Int), (-12 : Int), 0, 6, 0, 8, 0, 0, (-2 : Int), (-2 : Int), (-12 : Int), (-2 : Int), (-3 : Int), 0, (-7 : Int), 1, 0, 0, 14, 0, (-1 : Int), 8, 8, 0, 2, 0, 1, 1, (-9 : Int), (-2 : Int), (-1 : Int), (-12 : Int), (-7 : Int), 0, 11, 11, 11, 0, (-5 : Int), 0, 11, 1, 13, (-1 : Int), 11, 11, (-9 : Int), 0, (-1 : Int), 1, (-2 : Int), (-4 : Int), (-6 : Int), 0, 0, 1, 0, 0, (-5 : Int), 0, (-7 : Int), 7]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 209 = 1 := rfl
theorem free0_1 : ColCert4.nthZ V0 216 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 209 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 216 = 7 := rfl

end BianchiS107
