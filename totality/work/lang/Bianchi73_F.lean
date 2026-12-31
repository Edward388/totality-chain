/-
  lang/Bianchi73_F — the triangular end of the column-operation certificate of Bianchi73 (certgen2.py): the final 223 × 223 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -576.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.Bianchi73_3
import lang.ColCert3

namespace Bianchi73

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C223, C225, C5, C229, C231, C233, C235, C237, C239, C241, C243, C248, C250, C252, C255, C258, C262, C265, C267, C274, C278, C281, C284, C288, C293, C298, C303, C311, C315, C317, C320, C324, C329, C332, C338, C344, C349, C351, C354, C358, C365, C368, C373, C382, C385, C388, C391, C396, C401, C406, C410, C420, C424, C427, C430, C435, C443, C449, C460, C444, C484, C487, C490, C495, C500, C503, C522, C527, C533, C538, C543, C564, C567, C570, C574, C579, C594, C599, C614, C619, C635, C652, C654, C657, C661, C666, C671, C687, C701, C706, C710, C713, C717, C728, C739, C756, C758, C772, C776, C780, C786, C789, C791, C793, C797, C801, C803, C806, C813, C816, C819, C830, C835, C840, C842, C847, C854, C857, C862, C878, C890, C898, C909, C921, C933, C943, C957, C970, C980, C995, C999, C1003, C1010, C1014, C1020, C1022, C1029, C1034, C1038, C142, C1043, C1045, C1050, C1055, C1068, C1075, C1077, C1081, C1090, C1095, C1104, C1112, C1115, C1120, C1128, C1148, C1153, C1155, C1163, C1165, C1170, C1174, C1176, C1180, C1193, C1198, C1202, C1204, C1211, C1217, C1226, C1237, C1239, C1243, C1252, C1255, C1257, C1259, C1263, C1267, C1276, C1287, C1296, C1303, C1313, C1253, C1331, C1338, C1343, C1355, C1368, C1375, C1384, C1395, C1405, C1407, C1418, C1429, C1431, C1438, C1171, C1444, C1451, C1454, C1456, C1458, C1463, C1465, C1470, C1475, C213, C1479, C1482, C1484, C1487, C1489, C1492, C1495, C1496, C1497]

theorem FS : (S1275 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 223 S1275 = (-576 : Int) :=
  (congrArg (det LibInt.intR 223) FS).trans
    ((det_tri LibInt.intR 223 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 223 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 223 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -576 ≠ 0. -/
theorem det_minor : det LibInt.intR 223 S0 = (-576 : Int) := (t1275).trans final

theorem det_ne : det LibInt.intR 223 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end Bianchi73

#print axioms Bianchi73.FS
#print axioms Bianchi73.final
#print axioms Bianchi73.det_minor
#print axioms Bianchi73.det_ne
