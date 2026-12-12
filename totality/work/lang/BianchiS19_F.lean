/-
  lang/BianchiS19_F — the triangular end of the column-operation certificate of BianchiS19 (certgen2.py): the final 39 × 39 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -54.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS19_0
import lang.ColCert3

namespace BianchiS19

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C42, C45, C47, C51, C53, C55, C57, C61, C65, C67, C72, C80, C82, C85, C89, C92, C97, C74, C108, C114, C117, C124, C129, C133, C139, C141, C120, C143, C134, C155, C151, C160, C164, C167, C170, C171]

theorem FS : (S133 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 39 S133 = (-54 : Int) :=
  (congrArg (det LibInt.intR 39) FS).trans
    ((det_tri LibInt.intR 39 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 39 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 39 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -54 ≠ 0. -/
theorem det_minor : det LibInt.intR 39 S0 = (-54 : Int) := (t133).trans final

theorem det_ne : det LibInt.intR 39 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiS19
