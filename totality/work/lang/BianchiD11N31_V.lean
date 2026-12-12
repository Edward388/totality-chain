/-
  lang/BianchiD11N31_V — the kernel vectors V0..V1 of the relation matrix of BianchiD11N31 (certgen2.py);
  at the free columns [61, 64] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiD11N31

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 0, 0, 1, 0, 2, 3, 0, 3, 2, 2, 1, 0, (-2 : Int), 1, 0, (-1 : Int), 1, 0, 1, 1, 3, 1, 4, 3, (-1 : Int), 3, 0, (-1 : Int), 0, 3, (-3 : Int), 0, (-3 : Int), (-1 : Int), 0, 1, 1, 0, 0, 0, 1, (-2 : Int), 1, 0, 0, 0, 0, 0, (-2 : Int), (-2 : Int), 0, 3, 0, 0, 0]
def V1 : List Int := [0, 3, 4, (-3 : Int), 0, 1, 0, 2, 0, 1, (-3 : Int), (-3 : Int), (-2 : Int), 3, 2, 3, 0, 0, 2, 2, 1, 0, (-2 : Int), (-2 : Int), 0, (-1 : Int), 1, 0, 1, 1, 0, 1, 1, 0, (-1 : Int), 0, 0, (-1 : Int), 0, 0, 0, 0, 0, (-1 : Int), 0, 1, (-2 : Int), 0, 0, 3, 1, (-2 : Int), 1, 0, 0, 0, 0, (-3 : Int), (-2 : Int), (-2 : Int), 0, 0, 0, (-3 : Int), 3]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 61 = 3 := rfl
theorem free0_1 : ColCert4.nthZ V0 64 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 61 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 64 = 3 := rfl

end BianchiD11N31
