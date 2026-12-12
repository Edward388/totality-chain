/-
  lang/BianchiS25_F — the triangular end of the column-operation certificate of BianchiS25 (certgen2.py): the final 51 × 51 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -576.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS25_0
import lang.ColCert3

namespace BianchiS25

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C55, C59, C61, C67, C73, C74, C82, C83, C69, C99, C102, C110, C113, C114, C125, C133, C143, C148, C144, C156, C136, C165, C171, C179, C181, C185, C172, C190, C193, C186, C210, C212, C215, C217, C219, C222, C227, C230, C224, C232, C241, C244, C248, C250, C251, C252, C254, C255]

theorem FS : (S205 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 51 S205 = (-576 : Int) :=
  (congrArg (det LibInt.intR 51) FS).trans
    ((det_tri LibInt.intR 51 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 51 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 51 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -576 ≠ 0. -/
theorem det_minor : det LibInt.intR 51 S0 = (-576 : Int) := (t205).trans final

theorem det_ne : det LibInt.intR 51 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiS25
