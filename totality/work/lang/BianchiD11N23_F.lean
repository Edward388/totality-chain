/-
  lang/BianchiD11N23_F — the triangular end of the column-operation certificate of BianchiD11N23 (certgen2.py): the final 47 × 47 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -132.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N23_0
import lang.ColCert3

namespace BianchiD11N23

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C48, C47, C62, C50, C70, C80, C89, C91, C64, C109, C112, C120, C128, C145, C147, C156, C168, C173, C175, C188, C189, C199, C206, C211, C226, C201, C241, C249, C257, C251, C259, C282, C261, C284, C309, C311, C302, C286, C331, C326, C341, C348, C353, C358, C359]

theorem FS : (S313 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 47 S313 = (-132 : Int) :=
  (congrArg (det LibInt.intR 47) FS).trans
    ((det_tri LibInt.intR 47 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 47 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 47 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -132 ≠ 0. -/
theorem det_minor : det LibInt.intR 47 S0 = (-132 : Int) := (t313).trans final

theorem det_ne : det LibInt.intR 47 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD11N23
