/-
  lang/BianchiW97_F — the triangular end of the column-operation certificate of BianchiW97 (certgen2.py): the final 295 × 295 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -5184.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW97_2
import lang.ColCert3

namespace BianchiW97

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C296, C298, C300, C303, C306, C308, C310, C312, C315, C317, C320, C323, C326, C329, C331, C333, C335, C337, C339, C341, C343, C345, C347, C349, C351, C353, C355, C357, C359, C361, C363, C365, C367, C369, C371, C373, C375, C377, C379, C381, C383, C385, C387, C389, C391, C393, C395, C397, C399, C401, C403, C406, C408, C410, C412, C414, C416, C419, C421, C423, C426, C428, C430, C432, C435, C437, C439, C442, C445, C448, C451, C453, C456, C458, C462, C465, C469, C474, C480, C484, C486, C491, C493, C495, C497, C501, C504, C506, C508, C511, C513, C515, C522, C525, C530, C532, C535, C540, C546, C551, C554, C558, C562, C567, C573, C581, C583, C591, C597, C602, C607, C612, C615, C620, C627, C634, C637, C640, C643, C650, C654, C658, C661, C666, C669, C672, C674, C677, C679, C682, C684, C691, C694, C696, C702, C708, C711, C716, C722, C727, C733, C736, C743, C746, C751, C753, C758, C762, C767, C771, C773, C779, C784, C788, C792, C795, C800, C806, C808, C815, C822, C825, C829, C837, C841, C847, C849, C856, C859, C862, C867, C870, C877, C882, C887, C892, C894, C897, C900, C904, C907, C910, C912, C914, C920, C927, C933, C937, C944, C951, C955, C959, C962, C966, C970, C976, C979, C982, C988, C990, C992, C998, C1006, C1008, C1011, C1017, C1019, C1024, C1028, C1030, C1033, C1036, C1038, C1042, C1046, C1053, C1056, C1062, C1066, C1069, C1074, C1084, C1093, C980, C1099, C1108, C1114, C1121, C1124, C1127, C1141, C1146, C1148, C1153, C1157, C1167, C1171, C1174, C1177, C1180, C1182, C1184, C1187, C1190, C1192, C1199, C1202, C1205, C1217, C1228, C253, C1236, C1242, C1249, C1253, C1259, C1263, C1269, C1278, C1282, C1290, C1296, C1260, C1308, C1314, C1321, C1331, C1341, C1346, C1354, C1364, C1366, C1368, C1371, C1373, C1381, C1392, C1394, C1400, C1407, C1185, C1413, C1401, C1418, C1385, C1424, C1427, C1430, C1433, C1434, C1435, C1432]

theorem FS : (S1141 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 295 S1141 = (-5184 : Int) :=
  (congrArg (det LibInt.intR 295) FS).trans
    ((det_tri LibInt.intR 295 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 295 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 295 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -5184 ≠ 0. -/
theorem det_minor : det LibInt.intR 295 S0 = (-5184 : Int) := (t1141).trans final

theorem det_ne : det LibInt.intR 295 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiW97
