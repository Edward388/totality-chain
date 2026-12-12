/-
  lang/BianchiD7N23_F — the triangular end of the column-operation certificate of BianchiD7N23 (certgen2.py): the final 47 × 47 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -22.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N23_0
import lang.ColCert3

namespace BianchiD7N23

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C48, C47, C56, C62, C65, C72, C75, C79, C81, C87, C93, C98, C76, C103, C112, C115, C122, C116, C68, C128, C135, C138, C143, C152, C161, C27, C169, C171, C178, C183, C188, C196, C203, C204, C222, C232, C241, C244, C236, C257, C260, C270, C274, C273, C276]

theorem FS : (S230 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 47 S230 = (-22 : Int) :=
  (congrArg (det LibInt.intR 47) FS).trans
    ((det_tri LibInt.intR 47 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 47 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 47 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -22 ≠ 0. -/
theorem det_minor : det LibInt.intR 47 S0 = (-22 : Int) := (t230).trans final

theorem det_ne : det LibInt.intR 47 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD7N23
