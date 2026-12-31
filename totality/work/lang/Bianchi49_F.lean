/-
  lang/Bianchi49_F — the triangular end of the column-operation certificate of Bianchi49 (certgen2.py): the final 151 × 151 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -1536.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.Bianchi49_1
import lang.ColCert3

namespace Bianchi49

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C151, C153, C156, C159, C161, C163, C165, C167, C169, C173, C179, C182, C185, C188, C192, C198, C202, C207, C210, C211, C209, C215, C219, C220, C228, C230, C236, C241, C247, C250, C257, C261, C265, C268, C272, C277, C279, C281, C283, C285, C291, C293, C295, C298, C301, C304, C309, C314, C321, C324, C332, C305, C340, C346, C354, C356, C359, C363, C367, C370, C377, C380, C65, C383, C387, C395, C398, C405, C413, C424, C427, C439, C443, C452, C456, C459, C465, C467, C470, C473, C479, C482, C484, C492, C496, C499, C502, C429, C511, C515, C518, C523, C526, C529, C531, C534, C537, C542, C547, C554, C561, C555, C566, C569, C574, C580, C582, C590, C600, C603, C608, C613, C620, C624, C631, C640, C643, C648, C653, C665, C668, C673, C679, C684, C686, C690, C693, C697, C699, C706, C698, C715, C722, C728, C734, C739, C743, C735, C748, C754, C750, C756, C758, C760, C763, C757, C764, C761]

theorem FS : (S614 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 151 S614 = (-1536 : Int) :=
  (congrArg (det LibInt.intR 151) FS).trans
    ((det_tri LibInt.intR 151 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 151 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 151 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -1536 ≠ 0. -/
theorem det_minor : det LibInt.intR 151 S0 = (-1536 : Int) := (t614).trans final

theorem det_ne : det LibInt.intR 151 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end Bianchi49

#print axioms Bianchi49.FS
#print axioms Bianchi49.final
#print axioms Bianchi49.det_minor
#print axioms Bianchi49.det_ne
