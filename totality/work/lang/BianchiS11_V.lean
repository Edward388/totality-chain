/-
  lang/BianchiS11_V — the kernel vectors V0..V1 of the relation matrix of BianchiS11 (certgen2.py);
  at the free columns [23, 24] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiS11

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 0, (-3 : Int), (-3 : Int), (-2 : Int), (-3 : Int), (-2 : Int), 0, 3, 1, 4, (-2 : Int), 1, 1, 2, 0, 2, 0, 3, 2, 4, 3, 0]
def V1 : List Int := [0, 3, 8, (-3 : Int), 0, 0, (-4 : Int), 0, (-4 : Int), 0, 0, (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), 4, 0, 4, 0, 0, 1, (-1 : Int), 0, 3]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 23 = 3 := rfl
theorem free0_1 : ColCert4.nthZ V0 24 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 23 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 24 = 3 := rfl

end BianchiS11
