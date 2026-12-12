/-
  lang/BianchiD11N5_F — the triangular end of the column-operation certificate of BianchiD11N5 (certgen2.py): the final 11 × 11 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -2.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N5_0
import lang.ColCert3

namespace BianchiD11N5

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C12, C13, C3, C15, C25, C28, C30, C24, C31, C27]

theorem FS : (S21 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 11 S21 = (-2 : Int) :=
  (congrArg (det LibInt.intR 11) FS).trans
    ((det_tri LibInt.intR 11 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 11 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 11 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -2 ≠ 0. -/
theorem det_minor : det LibInt.intR 11 S0 = (-2 : Int) := (t21).trans final

theorem det_ne : det LibInt.intR 11 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD11N5
