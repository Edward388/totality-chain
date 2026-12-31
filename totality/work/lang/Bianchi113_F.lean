/-
  lang/Bianchi113_F — the triangular end of the column-operation certificate of Bianchi113 (certgen2.py): the final 343 × 343 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 3584.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.Bianchi113_5
import lang.ColCert3

namespace Bianchi113

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C343, C345, C5, C349, C351, C353, C355, C357, C359, C361, C363, C368, C370, C372, C375, C378, C381, C384, C386, C393, C395, C397, C400, C403, C408, C413, C416, C423, C428, C431, C434, C439, C444, C447, C452, C458, C462, C464, C467, C471, C476, C479, C485, C492, C495, C498, C501, C506, C510, C515, C521, C531, C536, C538, C540, C543, C546, C551, C555, C557, C559, C562, C566, C571, C573, C577, C579, C582, C585, C590, C595, C600, C602, C612, C622, C625, C630, C637, C644, C653, C664, C671, C678, C685, C688, C693, C697, C703, C714, C724, C730, C732, C735, C739, C744, C748, C757, C765, C770, C772, C778, C781, C784, C795, C803, C807, C817, C820, C822, C827, C829, C832, C835, C838, C840, C842, C844, C848, C853, C856, C860, C863, C873, C880, C883, C886, C891, C896, C903, C915, C921, C925, C934, C937, C949, C957, C959, C961, C964, C969, C972, C974, C981, C984, C987, C990, C997, C1004, C1009, C1022, C1030, C1033, C1036, C1040, C1045, C1049, C1061, C1065, C1068, C1070, C1076, C1084, C1090, C1097, C1104, C1117, C1129, C1137, C1140, C1150, C1157, C1166, C1180, C1190, C1197, C1201, C1205, C1208, C1212, C1215, C1130, C1222, C1226, C1232, C1235, C1242, C1251, C1254, C1265, C1270, C1277, C1283, C1287, C1289, C1294, C1299, C1304, C1309, C1324, C1332, C1339, C1345, C1350, C1355, C1358, C1361, C1365, C1368, C1371, C1373, C1377, C1380, C1385, C1391, C1396, C1403, C1414, C1425, C1429, C1443, C1446, C1454, C1465, C1472, C1490, C1497, C1504, C1511, C1520, C1526, C1532, C1535, C1538, C1552, C1555, C1558, C1562, C1566, C1577, C1585, C1591, C1595, C1568, C1620, C1622, C1625, C1634, C1638, C1654, C1656, C1258, C1682, C1684, C1689, C1703, C1716, C1731, C1743, C1749, C1752, C1755, C1760, C1771, C1782, C1797, C1810, C1821, C1830, C1834, C1837, C1847, C1852, C1835, C1868, C1888, C1907, C1911, C1934, C1957, C1014, C1966, C1971, C1976, C1981, C1985, C1992, C1996, C2005, C2009, C2017, C2023, C2039, C2047, C2050, C2064, C2069, C2084, C2098, C2100, C1811, C2106, C2109, C2112, C2121, C2137, C2152, C2155, C2168, C2180, C2183, C2185, C2188, C2190, C2200, C2214, C2226, C2230, C2248, C2257, C2273, C2285, C2290, C2304, C2316, C2323, C2326, C2335, C2342, C2344, C2309, C2346, C2347, C2359, C2366, C2375, C2373, C2383, C2390, C2387, C2392]

theorem FS : (S2050 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 343 S2050 = (3584 : Int) :=
  (congrArg (det LibInt.intR 343) FS).trans
    ((det_tri LibInt.intR 343 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 343 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 343 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 3584 ≠ 0. -/
theorem det_minor : det LibInt.intR 343 S0 = (3584 : Int) := (t2050).trans final

theorem det_ne : det LibInt.intR 343 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end Bianchi113

#print axioms Bianchi113.FS
#print axioms Bianchi113.final
#print axioms Bianchi113.det_minor
#print axioms Bianchi113.det_ne
