/-
  lang/BianchiD7N79_V — the kernel vectors V0..V2 of the relation matrix of BianchiD7N79 (certgen2.py);
  at the free columns [151, 159, 160] they form a diagonal matrix with nonzero diagonal, so they are independent.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert4

namespace BianchiD7N79

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, (-2 : Int), (-2 : Int), 0, 0, 0, 0, 1, 0, 0, 1, 0, (-1 : Int), 1, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, (-2 : Int), 0, 0, (-1 : Int), (-1 : Int), (-1 : Int), 0, 0, (-1 : Int), 0, (-2 : Int), 0, 0, 2, 2, 0, 0, 0, (-1 : Int), (-1 : Int), 0, 0, 0, 0, 0, (-2 : Int), 0, 2, 2, 2, 0, (-2 : Int), 0, 2, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), (-2 : Int), (-1 : Int), 0, 0, 0, 0, 2, 0, 0, (-2 : Int), (-2 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, (-2 : Int), 0, (-1 : Int), (-2 : Int), 1, 0, 0, 1, 0, 2, 2, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, (-1 : Int), 0, 1, 2, (-1 : Int), 0, 0, (-1 : Int), 0, 0, (-2 : Int), (-2 : Int), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def V1 : List Int := [0, 0, 1, 0, 0, 3, 3, (-2 : Int), 0, (-6 : Int), (-5 : Int), 6, 6, 0, (-1 : Int), 0, (-1 : Int), (-1 : Int), 0, 4, 0, 0, 5, 0, (-6 : Int), (-1 : Int), 0, (-1 : Int), (-4 : Int), 0, (-1 : Int), 0, (-1 : Int), 0, 0, (-5 : Int), (-2 : Int), 0, 7, 0, 0, 5, 5, 6, 0, 3, 0, (-1 : Int), 6, 0, 0, (-7 : Int), (-6 : Int), 0, 0, 0, 1, 6, 4, 4, 2, (-1 : Int), 0, 6, 0, (-4 : Int), (-6 : Int), (-4 : Int), 2, 6, 6, (-6 : Int), 0, (-4 : Int), (-4 : Int), 0, 0, 4, 0, (-1 : Int), 0, 4, (-3 : Int), 4, 1, 0, 2, 0, 3, (-1 : Int), (-1 : Int), 0, 6, 6, 5, 1, 1, 0, 1, (-3 : Int), 0, 6, 4, 6, (-2 : Int), 0, 0, 3, 2, (-2 : Int), 3, (-2 : Int), (-6 : Int), (-7 : Int), (-4 : Int), (-4 : Int), 4, 0, 3, 0, 7, 0, 6, 6, (-6 : Int), 0, 0, (-1 : Int), 0, (-6 : Int), (-7 : Int), (-1 : Int), 0, 5, 0, 0, 0, 0, 4, 1, 0, (-6 : Int), (-4 : Int), 0, 0, 0, 5, 0, 0, 6, 6, 0, 4, 3, 2, 0, 3, 0, 0, 3, 0]
def V2 : List Int := [0, 3, 4, (-3 : Int), 0, 3, 3, (-2 : Int), 0, (-6 : Int), (-5 : Int), 6, 6, 0, (-1 : Int), 0, (-4 : Int), (-1 : Int), 0, 4, 0, 0, 5, 0, (-6 : Int), (-1 : Int), 0, (-1 : Int), (-7 : Int), 0, (-4 : Int), 0, (-1 : Int), 0, 0, (-5 : Int), (-2 : Int), 0, 7, 0, 0, 5, 5, 6, 0, 3, 0, (-1 : Int), 6, 0, 0, (-7 : Int), (-6 : Int), 0, 0, 0, 1, 6, 4, 4, 2, (-1 : Int), 0, 6, 0, (-4 : Int), (-6 : Int), (-7 : Int), 2, 6, 3, (-6 : Int), 0, (-4 : Int), (-4 : Int), 0, 0, 4, 0, (-1 : Int), 0, 4, (-3 : Int), 4, 1, 0, 2, 0, 0, (-1 : Int), (-4 : Int), 0, 6, 6, 5, 1, 1, 0, 1, (-6 : Int), 0, 3, 4, 6, (-2 : Int), 0, 0, 3, (-1 : Int), (-2 : Int), 0, (-2 : Int), (-6 : Int), (-7 : Int), (-4 : Int), (-4 : Int), 4, 0, 3, 0, 7, 0, 6, 6, (-6 : Int), 0, 0, (-1 : Int), 0, (-6 : Int), (-7 : Int), (-1 : Int), 0, 5, 0, 0, 0, 0, 4, 1, 0, (-6 : Int), (-7 : Int), 0, 0, 0, 5, 0, 0, 6, 6, 0, 4, 3, 2, 0, 3, 0, (-3 : Int), 0, 3]

/-- independence: V_a has a nonzero entry at free column f_a and zero at the other free columns. -/
theorem free0_0 : ColCert4.nthZ V0 151 = 1 := rfl
theorem free0_1 : ColCert4.nthZ V0 159 = 0 := rfl
theorem free0_2 : ColCert4.nthZ V0 160 = 0 := rfl
theorem free1_0 : ColCert4.nthZ V1 151 = 0 := rfl
theorem free1_1 : ColCert4.nthZ V1 159 = 3 := rfl
theorem free1_2 : ColCert4.nthZ V1 160 = 0 := rfl
theorem free2_0 : ColCert4.nthZ V2 151 = 0 := rfl
theorem free2_1 : ColCert4.nthZ V2 159 = 0 := rfl
theorem free2_2 : ColCert4.nthZ V2 160 = 3 := rfl

end BianchiD7N79
