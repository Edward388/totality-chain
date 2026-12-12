/-
  lang/BianchiS107_F — the triangular end of the column-operation certificate of BianchiS107 (certgen2.py): the final 215 × 215 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -371.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS107_4
import lang.ColCert3

namespace BianchiS107

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C218, C221, C223, C226, C228, C230, C232, C238, C241, C243, C246, C251, C256, C259, C263, C270, C277, C280, C287, C298, C303, C306, C316, C322, C325, C328, C334, C337, C342, C352, C366, C377, C380, C389, C402, C413, C415, C428, C430, C433, C436, C439, C448, C451, C454, C460, C466, C469, C471, C476, C485, C487, C490, C495, C499, C513, C516, C523, C544, C547, C550, C416, C567, C570, C572, C585, C589, C592, C595, C604, C607, C621, C626, C629, C637, C649, C652, C666, C669, C684, C83, C696, C699, C707, C713, C726, C743, C759, C763, C765, C779, C781, C784, C792, C796, C798, C802, C808, C816, C818, C826, C835, C840, C842, C847, C852, C874, C876, C878, C881, C883, C885, C887, C889, C502, C900, C910, C914, C921, C923, C940, C942, C945, C953, C966, C972, C984, C988, C990, C1006, C1022, C1035, C1039, C1043, C1050, C1057, C1063, C1065, C1078, C1081, C1095, C1111, C1119, C1122, C1136, C1155, C1157, C1181, C1186, C1208, C1212, C1221, C1229, C1256, C1275, C1298, C1307, C1323, C1343, C1366, C1308, C1369, C1384, C1410, C1416, C1437, C1441, C1438, C1490, C1496, C1501, C1523, C1539, C1542, C1543, C1549, C1559, C1560, C1609, C1628, C1647, C1671, C1678, C1687, C1708, C1730, C1736, C1754, C1711, C1793, C1796, C1814, C1833, C1851, C1874, C1889, C1904, C1919, C1933, C1892, C1970, C1972, C2003, C1987, C2020, C2014, C2032, C2038, C2040, C2048, C2050, C2051]

theorem FS : (S1837 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 215 S1837 = (-371 : Int) :=
  (congrArg (det LibInt.intR 215) FS).trans
    ((det_tri LibInt.intR 215 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 215 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 215 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -371 ≠ 0. -/
theorem det_minor : det LibInt.intR 215 S0 = (-371 : Int) := (t1837).trans final

theorem det_ne : det LibInt.intR 215 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiS107
