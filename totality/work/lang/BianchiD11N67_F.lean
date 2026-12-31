/-
  lang/BianchiD11N67_F — the triangular end of the column-operation certificate of BianchiD11N67 (certgen2.py): the final 135 × 135 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -1683.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N67_4
import lang.ColCert3

namespace BianchiD11N67

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C136, C135, C150, C157, C159, C168, C170, C172, C176, C186, C189, C194, C198, C207, C210, C220, C187, C234, C246, C253, C262, C23, C24, C272, C265, C288, C295, C307, C315, C317, C322, C332, C343, C363, C367, C386, C408, C411, C369, C423, C445, C466, C477, C493, C517, C520, C533, C537, C539, C543, C545, C576, C579, C582, C608, C609, C636, C643, C651, C660, C668, C701, C715, C733, C764, C789, C534, C866, C901, C942, C981, C1021, C1023, C1028, C1030, C1033, C1074, C1076, C1103, C1118, C1148, C1178, C1180, C1187, C1152, C1193, C1228, C1265, C1305, C1307, C1309, C1270, C1372, C1378, C1408, C1411, C1413, C1409, C1419, C1383, C1441, C1456, C1479, C1501, C1505, C1511, C1482, C1537, C1549, C1550, C1580, C1588, C1609, C1610, C1617, C1623, C1618, C1651, C1656, C1675, C1682, C1695, C1709, C1720, C1712, C1734, C1749, C1760, C1762, C1779, C1787, C1789, C1790]

theorem FS : (S1656 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 135 S1656 = (-1683 : Int) :=
  (congrArg (det LibInt.intR 135) FS).trans
    ((det_tri LibInt.intR 135 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 135 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 135 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -1683 ≠ 0. -/
theorem det_minor : det LibInt.intR 135 S0 = (-1683 : Int) := (t1656).trans final

theorem det_ne : det LibInt.intR 135 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD11N67

#print axioms BianchiD11N67.FS
#print axioms BianchiD11N67.final
#print axioms BianchiD11N67.det_minor
#print axioms BianchiD11N67.det_ne
