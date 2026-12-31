/-
  lang/BianchiW73s_F — the triangular end of the column-operation certificate of BianchiW73s (certgen2.py): the final 222 × 222 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 1944.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW73s_3
import lang.ColCert3

namespace BianchiW73s

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C222, C1, C2, C225, C228, C229, C6, C232, C236, C238, C240, C242, C245, C247, C250, C252, C254, C256, C260, C263, C266, C268, C272, C280, C283, C285, C289, C293, C298, C301, C307, C315, C319, C322, C326, C328, C331, C333, C337, C343, C347, C351, C353, C357, C362, C367, C375, C384, C387, C394, C399, C404, C411, C417, C426, C437, C446, C462, C466, C470, C475, C479, C489, C504, C514, C525, C527, C529, C534, C538, C541, C543, C548, C550, C554, C566, C570, C585, C588, C594, C596, C603, C607, C616, C623, C630, C635, C644, C649, C661, C671, C91, C692, C695, C705, C709, C712, C731, C751, C99, C757, C762, C765, C778, C783, C790, C799, C811, C816, C826, C831, C846, C869, C877, C892, C898, C903, C907, C911, C917, C926, C933, C958, C973, C977, C981, C987, C961, C1000, C1017, C1025, C1028, C1048, C1062, C1065, C1081, C1091, C1096, C1103, C1118, C1120, C1122, C1124, C1127, C1145, C1150, C1152, C1159, C1164, C1166, C1171, C1177, C1182, C1199, C1204, C1207, C1211, C1215, C1221, C1226, C1233, C1239, C1246, C1248, C1250, C1255, C1258, C1271, C1279, C1285, C1295, C1240, C1324, C1339, C1343, C1348, C1353, C1359, C1368, C1377, C1379, C1382, C1388, C1391, C1393, C1395, C1398, C1402, C1407, C1409, C1414, C1415, C1428, C1437, C1445, C1452, C1459, C1462, C1466, C1468, C1472, C1403, C1482, C1487, C1491, C1495, C1497, C1499, C1504, C1506, C1508, C1512, C1514, C1518, C1521, C1523, C1522, C1525, C1527, C1529, C1531, C1532]

theorem FS : (S1311 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 222 S1311 = (1944 : Int) :=
  (congrArg (det LibInt.intR 222) FS).trans
    ((det_tri LibInt.intR 222 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 222 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 222 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 1944 ≠ 0. -/
theorem det_minor : det LibInt.intR 222 S0 = (1944 : Int) := (t1311).trans final

theorem det_ne : det LibInt.intR 222 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiW73s

#print axioms BianchiW73s.FS
#print axioms BianchiW73s.final
#print axioms BianchiW73s.det_minor
#print axioms BianchiW73s.det_ne
