/-
  lang/BianchiS59_F — the triangular end of the column-operation certificate of BianchiS59 (certgen2.py): the final 119 × 119 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -145.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS59_1
import lang.ColCert3

namespace BianchiS59

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C122, C125, C127, C132, C134, C136, C138, C144, C147, C149, C152, C157, C161, C166, C171, C174, C178, C181, C188, C197, C200, C203, C209, C213, C218, C221, C229, C235, C238, C240, C245, C251, C253, C255, C259, C262, C268, C263, C281, C287, C289, C294, C303, C308, C324, C327, C325, C338, C348, C355, C358, C365, C368, C371, C376, C393, C413, C395, C427, C430, C432, C441, C447, C450, C453, C463, C472, C474, C478, C483, C473, C498, C504, C507, C517, C521, C541, C553, C554, C555, C571, C581, C586, C524, C604, C609, C631, C633, C635, C641, C643, C655, C659, C661, C663, C672, C680, C687, C700, C704, C711, C716, C673, C718, C727, C728, C755, C764, C773, C781, C783, C796, C795, C805, C814, C815]

theorem FS : (S697 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 119 S697 = (-145 : Int) :=
  (congrArg (det LibInt.intR 119) FS).trans
    ((det_tri LibInt.intR 119 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 119 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 119 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -145 ≠ 0. -/
theorem det_minor : det LibInt.intR 119 S0 = (-145 : Int) := (t697).trans final

theorem det_ne : det LibInt.intR 119 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiS59

#print axioms BianchiS59.FS
#print axioms BianchiS59.final
#print axioms BianchiS59.det_minor
#print axioms BianchiS59.det_ne
