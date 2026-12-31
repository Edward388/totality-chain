/-
  lang/BianchiX73_F — the triangular end of the column-operation certificate of BianchiX73 (certgen2.py): the final 223 × 223 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 144.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiX73_3
import lang.ColCert3

namespace BianchiX73

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C223, C225, C5, C229, C231, C233, C235, C237, C239, C241, C243, C248, C250, C252, C255, C258, C262, C265, C267, C274, C278, C281, C284, C288, C293, C298, C303, C311, C315, C317, C320, C324, C329, C332, C338, C344, C349, C351, C354, C358, C365, C368, C373, C382, C385, C388, C391, C396, C401, C406, C410, C420, C424, C427, C430, C435, C443, C449, C460, C444, C484, C487, C490, C495, C500, C503, C522, C527, C533, C538, C543, C564, C567, C570, C574, C579, C594, C599, C614, C619, C635, C652, C654, C657, C661, C666, C671, C687, C701, C706, C710, C713, C717, C728, C739, C756, C758, C772, C776, C780, C786, C789, C791, C793, C797, C801, C803, C806, C813, C816, C819, C830, C835, C840, C842, C847, C854, C857, C862, C878, C890, C898, C909, C921, C933, C943, C957, C970, C980, C995, C999, C1003, C1010, C1014, C1020, C1022, C1029, C1034, C141, C1042, C1044, C1049, C1054, C1067, C1074, C1076, C1080, C1089, C1094, C1103, C1111, C1114, C1119, C1127, C1147, C1152, C1154, C1162, C1043, C1171, C1090, C1175, C1179, C1191, C1196, C1200, C1202, C1209, C1215, C1224, C1130, C1235, C1239, C1226, C1242, C1246, C1248, C1250, C1254, C1257, C1267, C1278, C1286, C1294, C1303, C1316, C1318, C1329, C1335, C1345, C1356, C1364, C1377, C1389, C1399, C1401, C1391, C1420, C1430, C1439, C1443, C1447, C1455, C1458, C1460, C1462, C1467, C1469, C1474, C1479, C213, C1483, C1488, C1490, C1493, C1495, C1492, C1496, C1475, C1499]

theorem FS : (S1277 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 223 S1277 = (144 : Int) :=
  (congrArg (det LibInt.intR 223) FS).trans
    ((det_tri LibInt.intR 223 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 223 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 223 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 144 ≠ 0. -/
theorem det_minor : det LibInt.intR 223 S0 = (144 : Int) := (t1277).trans final

theorem det_ne : det LibInt.intR 223 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiX73

#print axioms BianchiX73.FS
#print axioms BianchiX73.final
#print axioms BianchiX73.det_minor
#print axioms BianchiX73.det_ne
