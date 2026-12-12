/-
  lang/BianchiS17_V — the kernel vectors V0..V1 of the relation matrix of BianchiS17 (certgen2.py);
  at the free columns [35, 36] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiS17

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 1, 0, (-1 : Int), 0, (-1 : Int), 0, 0, 0, 5, 0, (-1 : Int), 0, 0, (-2 : Int), (-1 : Int), 1, 2, (-1 : Int), 2, 2, 0, (-1 : Int), 2, 1, 2, 5, 0, 0, (-1 : Int), 1, (-2 : Int), 1, 2, 2, 0]
def V1 : List Int := [0, 2, 3, (-2 : Int), (-1 : Int), 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, (-2 : Int), (-3 : Int), 1, 2, (-1 : Int), 0, 0, 0, 1, 2, (-1 : Int), 0, 1, 0, 0, 1, (-1 : Int), (-2 : Int), 1, 0, 0, 2]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 35 = 2 := rfl
theorem free0_1 : ColCert4.nthZ V0 36 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 35 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 36 = 2 := rfl

end BianchiS17
