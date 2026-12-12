/-
  lang/BianchiW109_F — the triangular end of the column-operation certificate of BianchiW109 (certgen2.py): the final 331 × 331 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 2916.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW109_3
import lang.ColCert3

namespace BianchiW109

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C332, C334, C336, C339, C342, C344, C346, C348, C351, C353, C356, C359, C362, C365, C367, C369, C371, C373, C375, C377, C379, C381, C383, C385, C387, C389, C391, C393, C395, C397, C399, C401, C403, C405, C407, C409, C411, C413, C415, C417, C419, C421, C423, C425, C427, C429, C431, C433, C435, C437, C439, C442, C444, C446, C448, C450, C452, C455, C457, C459, C461, C463, C465, C467, C470, C472, C474, C477, C479, C482, C485, C487, C489, C491, C494, C496, C500, C503, C506, C510, C512, C516, C518, C520, C522, C525, C529, C531, C533, C536, C538, C540, C544, C547, C552, C555, C558, C562, C567, C570, C576, C579, C584, C586, C591, C594, C601, C607, C612, C618, C624, C628, C633, C640, C642, C645, C648, C652, C656, C660, C663, C665, C667, C669, C671, C673, C675, C678, C680, C684, C687, C691, C697, C700, C705, C707, C711, C715, C720, C723, C728, C731, C735, C738, C741, C745, C748, C752, C757, C760, C764, C766, C770, C774, C783, C788, C797, C801, C806, C809, C812, C815, C824, C830, C833, C836, C842, C844, C847, C854, C858, C862, C869, C875, C877, C879, C883, C888, C891, C893, C896, C906, C915, C922, C924, C929, C934, C937, C940, C943, C946, C950, C960, C965, C968, C973, C977, C989, C999, C1003, C1010, C1020, C1027, C1030, C1032, C1035, C1038, C1042, C1045, C1048, C1051, C1053, C1057, C1060, C1063, C1066, C1070, C1075, C1080, C1090, C1094, C1097, C1103, C1105, C1112, C1114, C1121, C1123, C1129, C1135, C1138, C1143, C1149, C1156, C1158, C1164, C1169, C1172, C1176, C1178, C1180, C1183, C1186, C1192, C1195, C1200, C1204, C1209, C1213, C1218, C1224, C1067, C1227, C1230, C1233, C1238, C1241, C1250, C1254, C1256, C1258, C1260, C1264, C1268, C1271, C1273, C1281, C1283, C1290, C1296, C1302, C1305, C1311, C1313, C1318, C1321, C1324, C1327, C1330, C1332, C1337, C1342, C1348, C1351, C1357, C1361, C1364, C1368, C1370, C1376, C1379, C1387, C1395, C1400, C1409, C1418, C1420, C1422, C1432, C1440, C1445, C1450, C1455, C1466, C1472, C1477, C1480, C1457, C1485, C1489, C1493, C1497, C1502, C1505, C1509, C1449, C1494, C1518, C1524, C1529, C1534, C1535, C1540, C1545, C1548, C1552, C1555, C1556]

theorem FS : (S1226 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 331 S1226 = (2916 : Int) :=
  (congrArg (det LibInt.intR 331) FS).trans
    ((det_tri LibInt.intR 331 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 331 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 331 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 2916 ≠ 0. -/
theorem det_minor : det LibInt.intR 331 S0 = (2916 : Int) := (t1226).trans final

theorem det_ne : det LibInt.intR 331 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiW109
