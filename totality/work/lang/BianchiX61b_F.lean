/-
  lang/BianchiX61b_F — the triangular end of the column-operation certificate of BianchiX61b (certgen2.py): the final 187 × 187 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 480.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiX61b_2
import lang.ColCert3

namespace BianchiX61b

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C187, C189, C5, C193, C195, C197, C199, C201, C203, C205, C207, C212, C214, C216, C219, C222, C226, C229, C231, C238, C242, C245, C248, C252, C257, C262, C267, C30, C279, C281, C284, C287, C292, C295, C304, C310, C313, C40, C315, C318, C321, C44, C328, C330, C332, C335, C339, C346, C348, C352, C354, C357, C360, C365, C368, C373, C378, C385, C391, C394, C397, C402, C407, C414, C426, C268, C444, C452, C462, C467, C474, C483, C489, C499, C508, C511, C513, C517, C519, C522, C525, C528, C530, C534, C538, C543, C548, C555, C562, C568, C575, C580, C583, C587, C594, C597, C601, C604, C606, C609, C611, C614, C618, C621, C626, C628, C632, C637, C650, C660, C668, C671, C674, C679, C683, C695, C700, C702, C705, C710, C721, C726, C732, C745, C759, C766, C770, C776, C780, C782, C786, C797, C799, C801, C806, C808, C811, C815, C821, C824, C736, C781, C828, C831, C834, C842, C845, C849, C852, C858, C863, C867, C870, C875, C878, C883, C888, C892, C894, C896, C903, C890, C917, C919, C832, C921, C933, C935, C939, C944, C840, C953, C959, C960, C966, C968, C962, C974, C979, C985, C990, C994, C996, C997]

theorem FS : (S811 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 187 S811 = (480 : Int) :=
  (congrArg (det LibInt.intR 187) FS).trans
    ((det_tri LibInt.intR 187 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 187 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 187 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 480 ≠ 0. -/
theorem det_minor : det LibInt.intR 187 S0 = (480 : Int) := (t811).trans final

theorem det_ne : det LibInt.intR 187 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiX61b

#print axioms BianchiX61b.FS
#print axioms BianchiX61b.final
#print axioms BianchiX61b.det_minor
#print axioms BianchiX61b.det_ne
