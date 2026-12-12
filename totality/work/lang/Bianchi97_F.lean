/-
  lang/Bianchi97_F — the triangular end of the column-operation certificate of Bianchi97 (certgen2.py): the final 295 × 295 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -3840.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.Bianchi97_3
import lang.ColCert3

namespace Bianchi97

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C295, C297, C5, C301, C303, C305, C307, C309, C311, C313, C315, C320, C322, C324, C327, C330, C333, C336, C338, C345, C348, C350, C353, C356, C361, C366, C369, C30, C380, C383, C386, C391, C395, C398, C403, C406, C409, C412, C415, C420, C423, C428, C432, C442, C446, C448, C451, C50, C458, C52, C53, C466, C471, C474, C477, C482, C487, C490, C496, C504, C508, C511, C514, C519, C522, C527, C534, C544, C547, C549, C552, C556, C561, C564, C392, C576, C581, C584, C592, C598, C602, C612, C622, C634, C636, C639, C643, C651, C654, C663, C676, C681, C684, C687, C694, C699, C702, C709, C711, C715, C720, C724, C729, C738, C743, C748, C755, C764, C771, C775, C782, C788, C799, C807, C812, C814, C817, C821, C826, C833, C836, C845, C850, C856, C827, C867, C870, C873, C878, C883, C886, C900, C907, C910, C913, C916, C921, C926, C930, C941, C949, C665, C956, C959, C962, C965, C972, C981, C987, C992, C994, C998, C1002, C1008, C1014, C1020, C1025, C1032, C1034, C1036, C1039, C1046, C1050, C1052, C1057, C1061, C1064, C1072, C1078, C1081, C1084, C1088, C1092, C1099, C1104, C1111, C1118, C1131, C1143, C1151, C1155, C1158, C1161, C1172, C1188, C1198, C1214, C1217, C1231, C1236, C1246, C1253, C1263, C1265, C1268, C1275, C1289, C1296, C1308, C1315, C1319, C1324, C1339, C1348, C1351, C1364, C1369, C1376, C1379, C1385, C1388, C1391, C1405, C1410, C1413, C1419, C1423, C1436, C1438, C1441, C1451, C1453, C1456, C1459, C1464, C1475, C1488, C1491, C1494, C1497, C1509, C234, C1527, C1531, C1370, C1550, C1566, C1577, C1581, C1585, C1591, C1593, C1596, C1598, C1321, C1613, C1621, C1625, C1629, C1633, C1645, C1651, C1659, C1665, C1669, C1676, C1678, C1680, C1683, C1694, C1703, C1712, C1636, C1729, C1734, C1744, C1753, C1764, C1767, C1771, C1773, C1782, C1790, C1797, C1806, C1713, C1811, C1814, C1816, C1822, C1828, C1830, C1799, C1835, C1836, C1837, C1852, C1858, C1862, C1866, C1869, C1870]

theorem FS : (S1576 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 295 S1576 = (-3840 : Int) :=
  (congrArg (det LibInt.intR 295) FS).trans
    ((det_tri LibInt.intR 295 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 295 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 295 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -3840 ≠ 0. -/
theorem det_minor : det LibInt.intR 295 S0 = (-3840 : Int) := (t1576).trans final

theorem det_ne : det LibInt.intR 295 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end Bianchi97
