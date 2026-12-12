/-
  lang/BianchiD7N37_V — the kernel vectors V0..V1 of the relation matrix of BianchiD7N37 (certgen2.py);
  at the free columns [75, 76] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiD7N37

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 0, (-2 : Int), 0, 0, 1, 1, 0, (-1 : Int), 0, 2, 0, (-1 : Int), 0, (-3 : Int), 0, 0, (-1 : Int), 0, (-1 : Int), (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, (-2 : Int), 2, (-2 : Int), 0, 3, 2, 0, 1, 1, 0, 0, 0, 4, (-1 : Int), 1, 0, 0, 4, 0, 1, 4, 0, 0, 3, 2, (-3 : Int), (-3 : Int), 0, 0, 3, 0, 3, 0, 0, (-2 : Int), 3, 2, 4, 4, 0]
def V1 : List Int := [0, 4, 5, (-4 : Int), (-2 : Int), 0, 0, 1, 1, 0, (-1 : Int), 0, (-2 : Int), 0, (-1 : Int), 0, (-3 : Int), (-4 : Int), 0, (-5 : Int), 0, (-1 : Int), (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, (-2 : Int), 2, (-2 : Int), 0, 3, (-2 : Int), 0, 1, 1, 0, 0, 0, 0, (-1 : Int), 1, 0, 0, 0, 0, 1, 0, 0, 0, 3, 2, (-3 : Int), (-3 : Int), 0, 0, 3, 0, 3, 0, 0, (-2 : Int), (-1 : Int), 2, 0, 0, 4]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 75 = 4 := rfl
theorem free0_1 : ColCert4.nthZ V0 76 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 75 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 76 = 4 := rfl

end BianchiD7N37
