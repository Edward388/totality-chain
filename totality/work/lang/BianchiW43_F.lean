/-
  lang/BianchiW43_F — the triangular end of the column-operation certificate of BianchiW43 (certgen2.py): the final 133 × 133 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -189.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW43_0
import lang.ColCert3

namespace BianchiW43

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C134, C136, C138, C141, C144, C146, C148, C150, C153, C155, C158, C161, C164, C167, C169, C171, C173, C175, C177, C179, C181, C183, C185, C187, C190, C192, C194, C196, C198, C200, C202, C204, C206, C208, C210, C212, C215, C217, C219, C221, C223, C225, C227, C229, C231, C48, C234, C237, C239, C241, C244, C246, C249, C251, C253, C256, C259, C261, C264, C267, C270, C272, C274, C277, C280, C283, C286, C291, C296, C299, C301, C306, C309, C311, C314, C316, C319, C322, C325, C327, C331, C334, C338, C340, C342, C347, C352, C357, C362, C367, C370, C373, C376, C380, C384, C387, C391, C393, C398, C400, C402, C408, C411, C414, C419, C424, C429, C431, C436, C440, C444, C450, C455, C459, C462, C464, C452, C441, C475, C478, C483, C486, C489, C494, C496, C499, C501, C503, C502, C505]

theorem FS : (S373 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 133 S373 = (-189 : Int) :=
  (congrArg (det LibInt.intR 133) FS).trans
    ((det_tri LibInt.intR 133 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 133 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 133 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -189 ≠ 0. -/
theorem det_minor : det LibInt.intR 133 S0 = (-189 : Int) := (t373).trans final

theorem det_ne : det LibInt.intR 133 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiW43
