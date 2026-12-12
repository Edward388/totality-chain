/-
  lang/BianchiD7N53_V — the kernel vectors V0..V1 of the relation matrix of BianchiD7N53 (certgen2.py);
  at the free columns [107, 108] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiD7N53

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 0, 0, 2, 2, 1, 3, 0, 2, 4, 2, 2, (-4 : Int), (-3 : Int), 0, 0, 3, 3, (-4 : Int), (-1 : Int), 1, 1, 0, 0, (-1 : Int), 4, 0, 1, 3, 0, 0, (-1 : Int), (-3 : Int), 2, 1, 1, 4, 0, (-1 : Int), 2, (-1 : Int), (-4 : Int), (-3 : Int), 4, 2, 0, (-3 : Int), (-1 : Int), (-2 : Int), 0, (-3 : Int), (-1 : Int), 0, 1, 4, 1, 4, 4, 0, 0, 6, 0, 4, 3, 0, 1, 0, (-1 : Int), (-1 : Int), 0, 0, (-4 : Int), 2, 0, (-1 : Int), 0, (-1 : Int), 0, (-3 : Int), 1, 0, (-3 : Int), 1, (-1 : Int), 0, 3, 1, 0, 4, 3, 2, 1, 1, 0, 4, 2, 6, (-4 : Int), (-1 : Int), 0, (-1 : Int), (-3 : Int), 2, 0, 0, 2, 0]
def V1 : List Int := [0, 1, 2, (-1 : Int), 0, 1, 1, 0, 1, 0, 1, 2, 1, 1, (-2 : Int), (-1 : Int), 0, 0, 2, 2, (-2 : Int), (-2 : Int), 0, 0, 0, 0, (-1 : Int), 1, 0, 0, 1, 0, 0, (-1 : Int), (-1 : Int), 1, 0, 0, 1, 0, (-1 : Int), 0, (-2 : Int), (-2 : Int), (-1 : Int), 1, 0, 0, (-1 : Int), 0, 0, 0, (-1 : Int), 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 2, 2, 0, 1, 0, 0, 0, 0, 0, (-2 : Int), 0, 0, (-2 : Int), 0, (-1 : Int), 0, (-1 : Int), 1, 0, (-1 : Int), 1, 0, 0, 1, 1, 0, 2, 2, 1, 1, 1, 0, 2, 0, 2, (-2 : Int), (-1 : Int), 0, 0, (-1 : Int), 1, 0, (-1 : Int), 0, 1]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 107 = 2 := rfl
theorem free0_1 : ColCert4.nthZ V0 108 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 107 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 108 = 1 := rfl

end BianchiD7N53
