/-
  lang/BianchiW37_F — the triangular end of the column-operation certificate of BianchiW37 (certgen2.py): the final 115 × 115 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 108.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW37_0
import lang.ColCert3

namespace BianchiW37

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C116, C118, C120, C123, C126, C128, C130, C132, C135, C137, C140, C143, C146, C149, C151, C153, C155, C157, C159, C161, C163, C165, C167, C169, C171, C174, C176, C178, C180, C182, C184, C186, C188, C190, C193, C195, C197, C199, C201, C42, C203, C205, C207, C209, C211, C213, C216, C219, C221, C224, C227, C229, C232, C234, C236, C239, C242, C245, C248, C251, C254, C64, C259, C262, C265, C269, C272, C275, C277, C280, C283, C285, C287, C290, C293, C296, C299, C301, C305, C308, C310, C312, C315, C320, C325, C327, C329, C334, C336, C338, C342, C346, C351, C354, C358, C362, C367, C372, C374, C378, C359, C384, C389, C368, C398, C401, C405, C399, C410, C412, C414, C415]

theorem FS : (S301 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 115 S301 = (108 : Int) :=
  (congrArg (det LibInt.intR 115) FS).trans
    ((det_tri LibInt.intR 115 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 115 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 115 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 108 ≠ 0. -/
theorem det_minor : det LibInt.intR 115 S0 = (108 : Int) := (t301).trans final

theorem det_ne : det LibInt.intR 115 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiW37
