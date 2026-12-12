/-
  lang/BianchiD11N5_V — the kernel vectors V0..V1 of the relation matrix of BianchiD11N5 (certgen2.py);
  at the free columns [11, 12] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiD11N5

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 2, (-1 : Int), 0, 0, 1, 0, (-1 : Int), 0, 1, 0]
def V1 : List Int := [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 11 = 1 := rfl
theorem free0_1 : ColCert4.nthZ V0 12 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 11 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 12 = 1 := rfl

end BianchiD11N5
