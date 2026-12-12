/-
  lang/Bianchi101_F — the triangular end of the column-operation certificate of Bianchi101 (certgen2.py): the final 307 × 307 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 6800.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.Bianchi101_3
import lang.ColCert3

namespace Bianchi101

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C307, C309, C5, C313, C315, C317, C319, C321, C323, C325, C327, C332, C334, C336, C339, C342, C345, C348, C350, C357, C360, C362, C365, C368, C373, C378, C380, C387, C392, C394, C397, C400, C405, C412, C415, C424, C433, C435, C438, C442, C447, C450, C461, C468, C471, C474, C477, C482, C487, C491, C494, C502, C506, C509, C512, C517, C522, C525, C532, C537, C539, C542, C545, C550, C554, C563, C570, C576, C578, C583, C585, C589, C593, C597, C601, C604, C606, C608, C610, C612, C616, C619, C622, C624, C628, C632, C635, C638, C645, C648, C654, C657, C660, C665, C670, C673, C680, C683, C690, C693, C700, C704, C711, C716, C725, C734, C736, C739, C743, C472, C744, C757, C759, C764, C767, C771, C776, C781, C787, C796, C803, C805, C808, C812, C815, C824, C826, C830, C834, C840, C847, C850, C856, C858, C861, C868, C879, C887, C894, C896, C898, C901, C908, C915, C920, C923, C925, C931, C937, C940, C945, C947, C950, C955, C963, C972, C979, C982, C986, C990, C998, C1002, C1004, C1007, C1014, C1017, C1024, C1029, C1032, C1034, C1038, C1041, C1045, C1048, C1050, C1053, C1058, C1069, C1072, C1074, C1084, C1091, C1094, C1096, C1099, C1105, C1108, C1112, C1120, C1126, C1136, C1146, C1155, C1161, C1168, C1172, C1177, C1180, C1182, C1193, C1197, C1202, C1210, C1214, C1224, C1232, C1247, C1259, C1262, C1264, C1273, C1281, C1286, C1291, C1295, C1297, C1305, C1309, C1312, C1326, C1328, C1330, C1337, C1340, C1347, C1349, C1353, C1362, C1364, C1368, C1377, C1384, C1391, C1394, C1401, C1282, C1407, C1418, C1422, C1424, C1431, C1438, C1441, C1444, C1446, C1343, C1462, C1469, C1474, C1479, C1483, C1488, C1499, C1502, C1513, C1516, C1518, C1517, C1536, C1539, C1542, C1550, C1552, C1557, C1559, C1564, C1578, C1592, C1595, C1529, C1615, C1624, C1626, C1629, C1635, C278, C1640, C1642, C1654, C1658, C1661, C1664, C1681, C1696, C1702, C1705, C1718, C1720, C1731, C1733, C1736, C1747, C1749, C1757, C1738, C1772, C1773, C1777, C1782, C1787, C1790, C1791, C1795, C1796]

theorem FS : (S1490 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 307 S1490 = (6800 : Int) :=
  (congrArg (det LibInt.intR 307) FS).trans
    ((det_tri LibInt.intR 307 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 307 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 307 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 6800 ≠ 0. -/
theorem det_minor : det LibInt.intR 307 S0 = (6800 : Int) := (t1490).trans final

theorem det_ne : det LibInt.intR 307 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end Bianchi101
