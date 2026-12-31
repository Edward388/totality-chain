/-
  lang/Bianchi109_F — the triangular end of the column-operation certificate of Bianchi109 (certgen2.py): the final 331 × 331 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 864.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.Bianchi109_4
import lang.ColCert3

namespace Bianchi109

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C331, C333, C5, C337, C339, C341, C343, C345, C347, C349, C351, C356, C358, C360, C363, C366, C369, C372, C374, C381, C384, C386, C389, C392, C397, C400, C403, C407, C410, C413, C416, C420, C425, C430, C434, C442, C446, C449, C452, C457, C462, C465, C472, C478, C481, C484, C487, C492, C495, C504, C510, C519, C521, C524, C528, C533, C535, C539, C541, C544, C547, C552, C557, C562, C566, C572, C577, C580, C583, C588, C593, C597, C605, C613, C621, C624, C627, C632, C635, C652, C661, C671, C676, C679, C696, C699, C712, C728, C733, C740, C745, C752, C758, C768, C772, C774, C777, C781, C786, C789, C794, C797, C800, C803, C808, C813, C818, C822, C834, C841, C844, C847, C852, C859, C863, C869, C890, C892, C894, C899, C903, C923, C933, C936, C938, C941, C945, C949, C951, C955, C957, C961, C965, C988, C992, C1000, C1003, C1024, C1045, C1053, C1056, C1080, C1087, C1090, C1093, C1098, C1103, C1114, C1139, C1144, C1149, C1152, C1158, C1162, C1116, C1171, C1182, C1197, C1212, C1217, C1225, C1231, C1250, C1258, C1266, C1284, C1288, C1295, C1299, C1302, C1305, C1308, C1322, C1327, C1342, C1350, C1353, C1358, C1365, C1375, C1382, C1389, C1399, C1401, C1405, C1417, C1422, C1426, C1429, C1433, C1435, C1439, C1443, C1453, C1456, C1462, C1464, C1467, C1477, C1479, C1488, C1497, C1506, C1508, C1511, C1515, C1520, C1529, C1534, C1538, C1542, C1544, C1547, C1549, C1557, C1559, C1567, C1573, C1576, C1578, C1581, C1583, C1589, C1591, C1595, C1600, C1602, C1604, C1607, C1610, C1615, C1617, C1623, C1627, C1632, C1638, C1654, C1656, C1659, C1665, C1670, C1673, C1677, C1681, C1685, C1690, C1697, C1434, C1706, C1710, C1712, C1715, C1718, C1721, C1724, C1726, C1736, C1752, C1767, C1770, C1774, C1777, C1784, C1789, C1796, C1800, C1804, C1812, C1814, C1818, C1821, C1825, C1828, C1832, C1834, C1837, C1840, C1848, C1856, C1861, C1864, C1873, C1882, C1886, C1890, C1896, C1899, C1906, C1909, C1913, C1915, C1922, C1927, C1936, C1943, C1951, C1917, C1961, C1972, C1982, C1992, C1994, C2002, C2013, C2022, C2034, C2048, C2062, C2073, C2087, C2098, C2109, C2120, C2123, C2112, C2136, C2138, C2149, C2154, C2156, C2160, C2161, C2168, C2163, C2172, C2176, C2173, C2177]

theorem FS : (S1847 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 331 S1847 = (864 : Int) :=
  (congrArg (det LibInt.intR 331) FS).trans
    ((det_tri LibInt.intR 331 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 331 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 331 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 864 ≠ 0. -/
theorem det_minor : det LibInt.intR 331 S0 = (864 : Int) := (t1847).trans final

theorem det_ne : det LibInt.intR 331 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end Bianchi109

#print axioms Bianchi109.FS
#print axioms Bianchi109.final
#print axioms Bianchi109.det_minor
#print axioms Bianchi109.det_ne
