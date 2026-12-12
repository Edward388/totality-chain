/-
  lang/BianchiD11N31_F — the triangular end of the column-operation certificate of BianchiD11N31 (certgen2.py): the final 63 × 63 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -405.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N31_1
import lang.ColCert3

namespace BianchiD11N31

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C64, C63, C80, C88, C90, C98, C100, C102, C111, C118, C120, C130, C132, C83, C147, C150, C159, C164, C178, C189, C196, C197, C206, C217, C219, C198, C251, C271, C281, C299, C301, C314, C328, C337, C347, C352, C330, C368, C287, C370, C380, C408, C417, C425, C438, C411, C443, C439, C445, C460, C466, C469, C475, C480, C486, C481, C488, C499, C502, C500, C504]

theorem FS : (S442 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 63 S442 = (-405 : Int) :=
  (congrArg (det LibInt.intR 63) FS).trans
    ((det_tri LibInt.intR 63 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 63 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 63 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -405 ≠ 0. -/
theorem det_minor : det LibInt.intR 63 S0 = (-405 : Int) := (t442).trans final

theorem det_ne : det LibInt.intR 63 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD11N31
