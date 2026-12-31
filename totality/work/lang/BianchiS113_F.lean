/-
  lang/BianchiS113_F — the triangular end of the column-operation certificate of BianchiS113 (certgen2.py): the final 227 × 227 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 28672.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS113_5
import lang.ColCert3

namespace BianchiS113

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C230, C233, C235, C238, C240, C242, C244, C248, C251, C253, C256, C262, C266, C270, C280, C287, C289, C292, C297, C306, C309, C312, C320, C326, C328, C334, C29, C344, C348, C351, C357, C372, C375, C383, C387, C389, C392, C395, C403, C406, C409, C415, C424, C427, C430, C446, C451, C453, C455, C237, C461, C463, C470, C488, C492, C494, C497, C501, C511, C514, C520, C522, C525, C531, C539, C543, C546, C555, C566, C570, C574, C581, C587, C591, C597, C604, C615, C628, C631, C643, C646, C653, C660, C670, C672, C674, C682, C687, C696, C706, C709, C721, C734, C740, C745, C757, C759, C766, C770, C783, C785, C794, C806, C822, C824, C698, C856, C862, C864, C874, C882, C886, C888, C116, C908, C914, C918, C946, C962, C968, C984, C994, C1013, C947, C1017, C1030, C985, C1039, C1042, C1044, C1049, C1056, C1087, C1101, C1105, C1112, C922, C1133, C1155, C1177, C1198, C1228, C1255, C1287, C1289, C1297, C1300, C1306, C1308, C1258, C1329, C1102, C1334, C1344, C1356, C1386, C1390, C1420, C1434, C1461, C1466, C1490, C1496, C1498, C1518, C1521, C1532, C1535, C1537, C1548, C1558, C1580, C1587, C1603, C1617, C1634, C1661, C1666, C1672, C1675, C1701, C1703, C1728, C1730, C1757, C1760, C1702, C1762, C1801, C1827, C1834, C1855, C1876, C1884, C1906, C1928, C1930, C1953, C1955, C1976, C1978, C1997, C2015, C2028, C2042, C1767, C2067, C2083, C2098, C2123, C2136, C2173, C2184, C2198, C2207, C2209, C2227, C2239, C2251, C2257, C2263, C2267, C2272, C2273]

theorem FS : (S2047 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 227 S2047 = (28672 : Int) :=
  (congrArg (det LibInt.intR 227) FS).trans
    ((det_tri LibInt.intR 227 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 227 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 227 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 28672 ≠ 0. -/
theorem det_minor : det LibInt.intR 227 S0 = (28672 : Int) := (t2047).trans final

theorem det_ne : det LibInt.intR 227 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiS113

#print axioms BianchiS113.FS
#print axioms BianchiS113.final
#print axioms BianchiS113.det_minor
#print axioms BianchiS113.det_ne
