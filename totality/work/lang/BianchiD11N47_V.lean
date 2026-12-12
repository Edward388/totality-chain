/-
  lang/BianchiD11N47_V — the kernel vectors V0..V2 of the relation matrix of BianchiD11N47 (certgen2.py);
  at the free columns [92, 95, 96] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiD11N47

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), (-1 : Int), 1, 0, 0, (-1 : Int), 0, (-1 : Int), 0, 0, 1, 0, (-1 : Int), 0, 0, (-1 : Int), (-1 : Int), (-1 : Int), 1, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1 : Int), (-1 : Int), (-1 : Int), 0, (-1 : Int), 1, 0, (-1 : Int), 0, 0, (-1 : Int), 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0]
def V1 : List Int := [0, 0, 1, 0, 0, 1, 1, 7, 3, 3, 4, 0, 6, (-1 : Int), 0, 3, (-3 : Int), 1, 0, (-3 : Int), (-3 : Int), 0, 0, (-1 : Int), (-3 : Int), 4, 3, 3, (-4 : Int), 0, (-3 : Int), (-1 : Int), 0, 6, 1, (-1 : Int), 2, 1, (-4 : Int), (-5 : Int), (-2 : Int), 3, 0, (-1 : Int), 0, 0, (-3 : Int), 0, 0, (-8 : Int), 1, 0, 0, 0, 0, 2, 3, 1, 0, 5, 2, 5, (-4 : Int), (-6 : Int), (-7 : Int), 0, (-5 : Int), 3, 3, (-5 : Int), 0, 1, (-4 : Int), 2, 3, 4, (-1 : Int), 5, 5, 3, 0, 3, 0, 8, 0, 3, 2, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0]
def V2 : List Int := [0, 1, 4, (-1 : Int), 0, 1, 1, 4, 1, 1, 3, 0, 4, 0, 0, 3, (-3 : Int), 0, 0, (-3 : Int), (-3 : Int), 0, 0, 0, (-3 : Int), 2, 1, 1, (-2 : Int), 0, (-2 : Int), 0, 0, 4, 1, (-1 : Int), 1, 0, (-2 : Int), (-4 : Int), (-1 : Int), 2, 0, 0, 0, 0, (-3 : Int), 0, 0, (-5 : Int), 1, 0, 0, 0, 0, 3, 3, 0, 0, 3, 3, 4, (-3 : Int), (-4 : Int), (-4 : Int), 0, (-2 : Int), 1, 1, (-3 : Int), 0, 0, (-3 : Int), 1, 1, 3, 0, 2, 2, 1, 0, 3, 0, 5, 0, 3, 3, 0, 0, 2, 1, 1, 0, 0, (-1 : Int), 0, 1]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 92 = 1 := rfl
theorem free0_1 : ColCert4.nthZ V0 95 = 0 := rfl
theorem free0_2 : ColCert4.nthZ V0 96 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 92 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 95 = 1 := rfl
theorem free1_2 : ColCert4.nthZ V1 96 = 0 := rfl
theorem free2_0 : ColCert4.nthZ V2 92 = 0 := rfl
theorem free2_1 : ColCert4.nthZ V2 95 = 0 := rfl
theorem free2_2 : ColCert4.nthZ V2 96 = 1 := rfl

end BianchiD11N47
