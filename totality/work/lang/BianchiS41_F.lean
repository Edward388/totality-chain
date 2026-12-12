/-
  lang/BianchiS41_F — the triangular end of the column-operation certificate of BianchiS41 (certgen2.py): the final 82 × 82 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -80.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS41_1
import lang.ColCert3

namespace BianchiS41

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C85, C88, C90, C94, C96, C98, C100, C103, C107, C110, C115, C124, C128, C130, C134, C136, C139, C142, C21, C152, C155, C157, C163, C168, C173, C177, C184, C188, C195, C202, C205, C207, C209, C213, C215, C222, C228, C231, C191, C240, C243, C249, C256, C259, C263, C268, C274, C282, C288, C296, C298, C301, C304, C312, C313, C336, C343, C357, C372, C378, C386, C393, C388, C403, C410, C389, C412, C435, C421, C437, C453, C438, C464, C471, C477, C484, C489, C491, C492]

theorem FS : (S411 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 82 S411 = (-80 : Int) :=
  (congrArg (det LibInt.intR 82) FS).trans
    ((det_tri LibInt.intR 82 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 82 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 82 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -80 ≠ 0. -/
theorem det_minor : det LibInt.intR 82 S0 = (-80 : Int) := (t411).trans final

theorem det_ne : det LibInt.intR 82 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiS41
