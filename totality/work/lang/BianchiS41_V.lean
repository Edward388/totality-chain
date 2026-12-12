/-
  lang/BianchiS41_V — the kernel vectors V0..V2 of the relation matrix of BianchiS41 (certgen2.py);
  at the free columns [73, 83, 84] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiS41

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), (-1 : Int), 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, (-1 : Int), (-1 : Int), 0, 0, 0, 0, 0, (-1 : Int), 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 1, 0, (-1 : Int), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def V1 : List Int := [0, 0, 1, 0, 0, 2, 2, 1, 2, 0, 2, (-4 : Int), 0, 0, (-3 : Int), 3, 3, 3, 4, 3, 0, 4, 2, 0, 1, 3, 0, 3, 0, (-1 : Int), 0, 1, 2, 1, 1, 4, 0, 0, 0, 3, 0, 0, (-1 : Int), 3, 1, (-2 : Int), (-1 : Int), 0, 0, 0, (-1 : Int), 0, 0, 0, 0, (-1 : Int), 2, (-1 : Int), 0, 0, 0, 0, (-1 : Int), 0, 3, 0, 0, (-4 : Int), (-4 : Int), 3, 0, (-4 : Int), (-3 : Int), 0, 4, 4, 4, 0, (-1 : Int), (-2 : Int), (-1 : Int), 0, 0, 2, 0]
def V2 : List Int := [0, 1, 1, (-1 : Int), 0, 1, 1, 0, 1, 0, 1, (-1 : Int), 0, (-1 : Int), (-1 : Int), 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, (-1 : Int), 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1 : Int), 0, 1, 0, 0, (-1 : Int), (-1 : Int), 1, 1, (-1 : Int), 0, 0, 1, 1, 1, 0, 0, (-1 : Int), (-1 : Int), 0, (-1 : Int), 0, 1]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 73 = 1 := rfl
theorem free0_1 : ColCert4.nthZ V0 83 = 0 := rfl
theorem free0_2 : ColCert4.nthZ V0 84 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 73 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 83 = 2 := rfl
theorem free1_2 : ColCert4.nthZ V1 84 = 0 := rfl
theorem free2_0 : ColCert4.nthZ V2 73 = 0 := rfl
theorem free2_1 : ColCert4.nthZ V2 83 = 0 := rfl
theorem free2_2 : ColCert4.nthZ V2 84 = 1 := rfl

end BianchiS41
