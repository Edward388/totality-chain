/-
  lang/BianchiD7N2_F — the triangular end of the column-operation certificate of BianchiD7N2 (certgen2.py): the final 5 × 5 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -2.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N2_0
import lang.ColCert3

namespace BianchiD7N2

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C6, C7, C3, C8]

theorem FS : (S4 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 5 S4 = (-2 : Int) :=
  (congrArg (det LibInt.intR 5) FS).trans
    ((det_tri LibInt.intR 5 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 5 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 5 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -2 ≠ 0. -/
theorem det_minor : det LibInt.intR 5 S0 = (-2 : Int) := (t4).trans final

theorem det_ne : det LibInt.intR 5 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD7N2
