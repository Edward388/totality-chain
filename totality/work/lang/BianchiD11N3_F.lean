/-
  lang/BianchiD11N3_F — the triangular end of the column-operation certificate of BianchiD11N3 (certgen2.py): the final 7 × 7 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -3.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N3_0
import lang.ColCert3

namespace BianchiD11N3

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C8, C9, C3, C11, C13, C12]

theorem FS : (S7 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 7 S7 = (-3 : Int) :=
  (congrArg (det LibInt.intR 7) FS).trans
    ((det_tri LibInt.intR 7 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 7 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 7 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -3 ≠ 0. -/
theorem det_minor : det LibInt.intR 7 S0 = (-3 : Int) := (t7).trans final

theorem det_ne : det LibInt.intR 7 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD11N3
