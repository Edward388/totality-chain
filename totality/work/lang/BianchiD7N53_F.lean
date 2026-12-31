/-
  lang/BianchiD7N53_F — the triangular end of the column-operation certificate of BianchiD7N53 (certgen2.py): the final 107 × 107 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -1664.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N53_1
import lang.ColCert3

namespace BianchiD7N53

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C108, C107, C116, C120, C122, C127, C129, C131, C135, C142, C145, C150, C153, C160, C162, C166, C169, C177, C180, C184, C187, C193, C196, C203, C206, C212, C214, C219, C224, C234, C239, C242, C245, C248, C255, C260, C271, C273, C278, C204, C292, C295, C301, C304, C311, C316, C328, C339, C340, C366, C369, C374, C386, C389, C398, C404, C406, C412, C415, C422, C425, C430, C441, C454, C456, C461, C463, C477, C490, C493, C498, C503, C507, C435, C526, C457, C540, C555, C561, C575, C587, C598, C605, C607, C616, C624, C599, C626, C650, C659, C664, C666, C674, C681, C677, C699, C706, C720, C721, C734, C733, C748, C755, C757, C758]

theorem FS : (S652 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 107 S652 = (-1664 : Int) :=
  (congrArg (det LibInt.intR 107) FS).trans
    ((det_tri LibInt.intR 107 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 107 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 107 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -1664 ≠ 0. -/
theorem det_minor : det LibInt.intR 107 S0 = (-1664 : Int) := (t652).trans final

theorem det_ne : det LibInt.intR 107 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD7N53

#print axioms BianchiD7N53.FS
#print axioms BianchiD7N53.final
#print axioms BianchiD7N53.det_minor
#print axioms BianchiD7N53.det_ne
