/-
  lang/BianchiW103_F — the triangular end of the column-operation certificate of BianchiW103 (certgen2.py): the final 313 × 313 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 5508.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW103_2
import lang.ColCert3

namespace BianchiW103

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C314, C316, C318, C321, C324, C326, C328, C330, C333, C335, C338, C341, C344, C347, C349, C351, C353, C355, C357, C359, C361, C363, C365, C367, C369, C371, C373, C375, C377, C379, C381, C383, C385, C387, C389, C391, C393, C395, C397, C399, C401, C403, C405, C407, C409, C411, C413, C415, C417, C419, C421, C424, C426, C428, C430, C432, C434, C437, C439, C441, C443, C446, C448, C450, C453, C455, C457, C460, C463, C466, C469, C471, C474, C476, C480, C484, C488, C491, C495, C499, C501, C506, C508, C510, C512, C515, C518, C520, C523, C527, C529, C531, C537, C540, C544, C546, C550, C554, C560, C563, C569, C572, C576, C580, C584, C588, C594, C599, C602, C611, C614, C617, C624, C630, C638, C641, C644, C647, C651, C656, C662, C665, C673, C676, C678, C681, C684, C687, C689, C693, C697, C701, C704, C707, C711, C716, C722, C725, C728, C731, C735, C738, C742, C745, C752, C758, C760, C763, C770, C773, C777, C782, C784, C787, C791, C799, C809, C812, C819, C824, C827, C831, C835, C837, C839, C845, C847, C849, C852, C854, C856, C860, C864, C871, C875, C882, C886, C890, C181, C899, C908, C915, C919, C928, C932, C939, C942, C949, C952, C954, C959, C967, C972, C975, C983, C989, C997, C1007, C1016, C1019, C1030, C1040, C1048, C1055, C1058, C1065, C1067, C1069, C1073, C1077, C1081, C1083, C1087, C1092, C1098, C1105, C1108, C1111, C1115, C1119, C1121, C1124, C1126, C1129, C1132, C1134, C1138, C1141, C1145, C1148, C1151, C1156, C1160, C1164, C1168, C1171, C1174, C1177, C1181, C1184, C1187, C1189, C1194, C1198, C1200, C1203, C1211, C1220, C1223, C1229, C1235, C1238, C1243, C1135, C1249, C1204, C1253, C1257, C1260, C1267, C1270, C1274, C1276, C1278, C1280, C1286, C1293, C1295, C1301, C1309, C1314, C1321, C1323, C1330, C1335, C1341, C1343, C1346, C1351, C1356, C1358, C953, C1361, C1366, C1372, C1375, C1378, C1382, C1384, C1386, C1389, C1395, C1315, C1399, C1406, C1411, C1415, C1190, C1416, C1423, C1427, C1318, C1436, C1440, C1428, C1392, C1446, C1450, C1443, C1452]

theorem FS : (S1140 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 313 S1140 = (5508 : Int) :=
  (congrArg (det LibInt.intR 313) FS).trans
    ((det_tri LibInt.intR 313 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 313 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 313 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 5508 ≠ 0. -/
theorem det_minor : det LibInt.intR 313 S0 = (5508 : Int) := (t1140).trans final

theorem det_ne : det LibInt.intR 313 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiW103
