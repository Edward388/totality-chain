/-
  lang/BianchiX89_F — the triangular end of the column-operation certificate of BianchiX89 (certgen2.py): the final 271 × 271 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 1936.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiX89_4
import lang.ColCert3

namespace BianchiX89

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C271, C273, C5, C277, C279, C281, C283, C285, C287, C289, C291, C296, C298, C300, C303, C306, C309, C312, C314, C321, C324, C326, C329, C332, C337, C342, C345, C352, C357, C360, C363, C368, C373, C376, C381, C388, C391, C394, C397, C402, C407, C412, C416, C426, C430, C433, C436, C440, C445, C450, C457, C463, C469, C472, C475, C480, C487, C495, C503, C508, C518, C520, C523, C527, C532, C537, C547, C559, C566, C568, C571, C575, C580, C585, C591, C595, C599, C604, C608, C614, C83, C623, C627, C631, C639, C392, C659, C668, C671, C676, C690, C700, C703, C712, C714, C717, C720, C727, C735, C739, C749, C765, C768, C771, C776, C780, C792, C798, C806, C808, C812, C825, C834, C842, C852, C855, C858, C878, C881, C891, C901, C921, C929, C931, C940, C944, C947, C959, C964, C982, C992, C995, C1001, C1009, C1013, C1032, C1036, C1044, C1052, C1062, C1074, C1085, C1095, C1107, C1115, C1126, C1128, C1131, C1134, C1137, C1140, C1144, C1155, C1166, C1176, C1182, C1185, C1190, C1193, C1200, C1205, C718, C1222, C1231, C1238, C1241, C1247, C1259, C1276, C1292, C1312, C1331, C1350, C1352, C1209, C1391, C1397, C1417, C1419, C1422, C1428, C1446, C1465, C1483, C1239, C1447, C1490, C1496, C1501, C1506, C1521, C1523, C1525, C1527, C1530, C1533, C1535, C1540, C1550, C1552, C1567, C1075, C1579, C1582, C1596, C1605, C1607, C1610, C1614, C1611, C1640, C1651, C1657, C1662, C1666, C1668, C1673, C1675, C1684, C1696, C1707, C1709, C1721, C1723, C1729, C1734, C1741, C1749, C1751, C1753, C1756, C1760, C1772, C1777, C1782, C1785, C1792, C1803, C1809, C1817, C1824, C1831, C1843, C1858, C1871, C1877, C1881, C1893, C1895, C1794, C1918, C1920, C1936, C1942, C1944, C1953, C1955, C1966, C1971, C1973, C1983, C1937, C1990, C1995, C2000, C2002, C2005, C2006]

theorem FS : (S1736 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 271 S1736 = (1936 : Int) :=
  (congrArg (det LibInt.intR 271) FS).trans
    ((det_tri LibInt.intR 271 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 271 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 271 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 1936 ≠ 0. -/
theorem det_minor : det LibInt.intR 271 S0 = (1936 : Int) := (t1736).trans final

theorem det_ne : det LibInt.intR 271 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiX89

#print axioms BianchiX89.FS
#print axioms BianchiX89.final
#print axioms BianchiX89.det_minor
#print axioms BianchiX89.det_ne
