/-
  lang/BianchiS83_V — the kernel vectors V0..V1 of the relation matrix of BianchiS83 (certgen2.py);
  at the free columns [165, 168] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiS83

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, (-1 : Int), 0, 0, 2, (-2 : Int), 0, (-5 : Int), 2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, (-4 : Int), 0, 0, (-3 : Int), 2, 0, 0, (-4 : Int), 2, 0, 0, 1, (-4 : Int), (-4 : Int), 0, (-3 : Int), (-1 : Int), 0, (-2 : Int), (-2 : Int), 0, (-1 : Int), (-2 : Int), 4, 0, (-2 : Int), 0, 2, 0, 0, 1, 0, 5, 0, 3, (-2 : Int), (-2 : Int), (-4 : Int), 0, (-5 : Int), 0, (-5 : Int), 0, 2, 0, 0, 1, 1, 0, (-2 : Int), (-2 : Int), 0, 0, (-2 : Int), 0, 0, 3, (-1 : Int), 0, 5, 5, (-3 : Int), 0, (-5 : Int), 0, 0, (-3 : Int), 0, 0, (-3 : Int), 0, 0, (-5 : Int), 0, 0, 1, (-1 : Int), (-1 : Int), 0, 0, (-2 : Int), 0, 0, (-1 : Int), 1, 4, 0, 2, (-5 : Int), 0, (-3 : Int), (-1 : Int), (-1 : Int), (-4 : Int), 0, 0, (-3 : Int), 0, 0, (-1 : Int), (-1 : Int), (-2 : Int), 0, (-4 : Int), (-3 : Int), (-5 : Int), 0, 2, (-1 : Int), 0, 3, 0, 2, 0, (-5 : Int), (-4 : Int), (-6 : Int), 0, (-2 : Int), (-2 : Int), (-1 : Int), (-2 : Int), (-2 : Int), (-2 : Int), 0, 0, (-1 : Int), (-1 : Int), 0, 0, 1, 0, 2, (-2 : Int), 0, (-2 : Int), (-2 : Int), 0, (-1 : Int), (-1 : Int), (-1 : Int), 0, 2, 0, 2, 5, 0, 0, 0]
def V1 : List Int := [0, 1, 8, (-1 : Int), 0, 0, 1, 0, 0, 0, 4, (-1 : Int), (-1 : Int), (-1 : Int), (-2 : Int), 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 2, 0, 0, (-1 : Int), (-2 : Int), (-1 : Int), 0, 0, 2, 0, 0, 0, 3, (-2 : Int), 0, (-2 : Int), (-2 : Int), 0, (-3 : Int), (-3 : Int), (-1 : Int), 0, 0, 1, 3, 0, 0, (-8 : Int), 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, (-1 : Int), (-3 : Int), 1, (-2 : Int), (-4 : Int), 0, 0, (-4 : Int), 0, 0, (-3 : Int), (-4 : Int), 0, 1, 0, (-1 : Int), 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 0, (-1 : Int), 4, (-1 : Int), (-1 : Int), (-1 : Int), 0, 0, (-4 : Int), 0, 0, (-3 : Int), (-8 : Int), (-1 : Int), 0, (-1 : Int), (-1 : Int), 1, (-4 : Int), (-2 : Int), (-2 : Int), 0, 0, 0, 3, 0, (-1 : Int), (-4 : Int), (-4 : Int), 0, 0, 1, 4, 0, 0, 3, (-2 : Int), 0, (-3 : Int), 0, 1, 1, (-2 : Int), 0, (-3 : Int), 0, 1, 0, (-2 : Int), 0, 0, 0, 0, 0, (-2 : Int), (-2 : Int), 0, 0, (-8 : Int), 0, 0, 0, 0, 0, 1, 2, 1, (-4 : Int), (-4 : Int), 0, 0, (-4 : Int), (-1 : Int), 0, 0, (-1 : Int), 1]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 165 = 5 := rfl
theorem free0_1 : ColCert4.nthZ V0 168 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 165 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 168 = 1 := rfl

end BianchiS83
