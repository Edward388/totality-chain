/-
  lang/BianchiD7N79_F — the triangular end of the column-operation certificate of BianchiD7N79 (certgen2.py): the final 158 × 158 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -468.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N79_3
import lang.ColCert3

namespace BianchiD7N79

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C159, C158, C167, C171, C173, C180, C182, C184, C188, C194, C197, C202, C208, C214, C217, C226, C229, C239, C242, C249, C252, C259, C262, C267, C273, C280, C283, C286, C230, C295, C298, C307, C314, C322, C325, C331, C335, C342, C345, C351, C355, C365, C367, C373, C378, C386, C390, C396, C400, C406, C409, C418, C422, C432, C434, C437, C448, C467, C470, C475, C492, C504, C506, C509, C511, C67, C517, C519, C534, C544, C547, C565, C571, C549, C577, C583, C598, C611, C613, C615, C644, C650, C676, C702, C707, C711, C715, C737, C760, C677, C793, C798, C802, C805, C807, C828, C855, C857, C873, C882, C901, C875, C944, C395, C1001, C1002, C1037, C1003, C1067, C1078, C1080, C1112, C1117, C1151, C1120, C1199, C1219, C1221, C1231, C1248, C1251, C1262, C1264, C1266, C1272, C1277, C1284, C1297, C1316, C1334, C1350, C1365, C1373, C1376, C1379, C1383, C1353, C1408, C1398, C1417, C1430, C1439, C1449, C1459, C1467, C1478, C1488, C1506, C1508, C1525, C1527, C1520, C1528, C1540, C1543, C1544]

theorem FS : (S1387 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 158 S1387 = (-468 : Int) :=
  (congrArg (det LibInt.intR 158) FS).trans
    ((det_tri LibInt.intR 158 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 158 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 158 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -468 ≠ 0. -/
theorem det_minor : det LibInt.intR 158 S0 = (-468 : Int) := (t1387).trans final

theorem det_ne : det LibInt.intR 158 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD7N79

#print axioms BianchiD7N79.FS
#print axioms BianchiD7N79.final
#print axioms BianchiD7N79.det_minor
#print axioms BianchiD7N79.det_ne
