/-
  lang/BianchiS49_V — the kernel vectors V0..V2 of the relation matrix of BianchiS49 (certgen2.py);
  at the free columns [85, 96, 100] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiS49

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, (-1 : Int), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, (-1 : Int), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, (-1 : Int), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def V1 : List Int := [0, 0, (-2 : Int), 0, 2, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, (-1 : Int), 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 1, 0, 0, (-1 : Int), (-1 : Int), 1, 0, 0, (-1 : Int), 0, 0, 1, 2, (-1 : Int), 0, (-1 : Int), 0, 1, 0, 0, (-1 : Int), 1, 0, 0, (-1 : Int), 0, 0, 2, (-1 : Int), 0, (-1 : Int), 0, 0, 1, 0, 0, 0, 0, 1, 0, (-1 : Int), 0, 0, (-1 : Int), 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 1, 0, 0, 0, 0]
def V2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, (-1 : Int), 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1 : Int), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 85 = 1 := rfl
theorem free0_1 : ColCert4.nthZ V0 96 = 0 := rfl
theorem free0_2 : ColCert4.nthZ V0 100 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 85 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 96 = 1 := rfl
theorem free1_2 : ColCert4.nthZ V1 100 = 0 := rfl
theorem free2_0 : ColCert4.nthZ V2 85 = 0 := rfl
theorem free2_1 : ColCert4.nthZ V2 96 = 0 := rfl
theorem free2_2 : ColCert4.nthZ V2 100 = 1 := rfl

end BianchiS49
