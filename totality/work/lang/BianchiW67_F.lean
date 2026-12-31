/-
  lang/BianchiW67_F — the triangular end of the column-operation certificate of BianchiW67 (certgen2.py): the final 205 × 205 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 1485.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW67_1
import lang.ColCert3

namespace BianchiW67

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C206, C208, C210, C213, C216, C218, C220, C222, C225, C227, C230, C233, C236, C239, C241, C243, C245, C247, C249, C251, C253, C255, C257, C259, C261, C263, C265, C267, C269, C271, C273, C275, C277, C279, C281, C283, C285, C287, C289, C291, C293, C295, C297, C299, C301, C303, C305, C308, C310, C312, C314, C317, C319, C321, C323, C325, C327, C330, C332, C334, C336, C339, C341, C343, C347, C349, C352, C355, C359, C362, C365, C368, C370, C375, C378, C382, C385, C391, C395, C397, C401, C404, C406, C408, C412, C415, C420, C423, C429, C431, C433, C437, C441, C443, C448, C450, C454, C457, C460, C464, C469, C472, C478, C484, C490, C497, C502, C507, C510, C513, C519, C526, C529, C532, C535, C537, C540, C543, C546, C549, C551, C554, C557, C562, C565, C569, C575, C583, C586, C593, C596, C600, C606, C610, C615, C619, C622, C624, C628, C545, C632, C635, C639, C642, C644, C649, C302, C654, C661, C666, C670, C674, C676, C680, C683, C685, C694, C703, C710, C712, C715, C718, C722, C726, C730, C736, C739, C745, C752, C757, C765, C771, C777, C785, C727, C789, C795, C800, C806, C810, C814, C818, C821, C823, C509, C829, C832, C835, C838, C842, C844, C850, C855, C858, C831, C866, C871, C875, C877, C880, C874, C882]

theorem FS : (S678 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 205 S678 = (1485 : Int) :=
  (congrArg (det LibInt.intR 205) FS).trans
    ((det_tri LibInt.intR 205 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 205 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 205 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 1485 ≠ 0. -/
theorem det_minor : det LibInt.intR 205 S0 = (1485 : Int) := (t678).trans final

theorem det_ne : det LibInt.intR 205 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiW67

#print axioms BianchiW67.FS
#print axioms BianchiW67.final
#print axioms BianchiW67.det_minor
#print axioms BianchiW67.det_ne
