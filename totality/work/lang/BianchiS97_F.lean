/-
  lang/BianchiS97_F — the triangular end of the column-operation certificate of BianchiS97 (certgen2.py): the final 195 × 195 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 401472.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS97_3
import lang.ColCert3

namespace BianchiS97

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C198, C201, C203, C206, C208, C210, C212, C218, C223, C209, C229, C238, C240, C243, C253, C255, C258, C263, C273, C275, C277, C282, C284, C287, C290, C293, C301, C303, C306, C309, C317, C322, C330, C339, C347, C352, C355, C369, C382, C386, C389, C403, C406, C411, C419, C423, C425, C431, C433, C436, C439, C443, C445, C449, C455, C461, C464, C468, C470, C472, C474, C477, C480, C483, C488, C496, C499, C501, C509, C516, C519, C522, C527, C536, C556, C558, C564, C566, C573, C576, C597, C604, C611, C618, C621, C624, C638, C655, C657, C668, C93, C682, C685, C700, C715, C731, C734, C744, C754, C761, C764, C769, C778, C780, C789, C793, C801, C804, C809, C818, C822, C832, C835, C838, C849, C746, C858, C860, C863, C866, C871, C879, C900, C903, C909, C921, C936, C951, C953, C964, C968, C976, C979, C982, C984, C986, C989, C1003, C1015, C1019, C1033, C1035, C1042, C985, C1074, C1094, C1113, C1131, C1134, C1140, C1162, C1166, C1163, C1176, C1181, C1004, C1205, C1171, C1212, C1224, C1237, C1249, C1252, C1182, C1282, C1286, C1283, C1292, C1311, C1330, C1345, C1352, C1356, C1361, C1365, C1374, C1379, C1394, C1409, C1420, C1412, C1422, C1431, C1453, C1458, C1460, C1468, C1488, C1499, C1490, C1514, C1515]

theorem FS : (S1321 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 195 S1321 = (401472 : Int) :=
  (congrArg (det LibInt.intR 195) FS).trans
    ((det_tri LibInt.intR 195 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 195 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 195 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 401472 ≠ 0. -/
theorem det_minor : det LibInt.intR 195 S0 = (401472 : Int) := (t1321).trans final

theorem det_ne : det LibInt.intR 195 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiS97

#print axioms BianchiS97.FS
#print axioms BianchiS97.final
#print axioms BianchiS97.det_minor
#print axioms BianchiS97.det_ne
