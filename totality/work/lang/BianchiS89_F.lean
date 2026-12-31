/-
  lang/BianchiS89_F — the triangular end of the column-operation certificate of BianchiS89 (certgen2.py): the final 179 × 179 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 5808.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS89_3
import lang.ColCert3

namespace BianchiS89

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C182, C185, C187, C190, C192, C194, C196, C202, C205, C207, C210, C215, C219, C222, C227, C235, C238, C241, C249, C257, C261, C264, C270, C276, C278, C281, C287, C292, C294, C296, C303, C308, C313, C316, C324, C330, C333, C336, C343, C348, C356, C361, C365, C372, C381, C385, C387, C396, C400, C402, C405, C407, C413, C418, C421, C428, C431, C435, C437, C443, C445, C448, C451, C454, C464, C467, C476, C482, C489, C495, C500, C503, C505, C510, C512, C515, C517, C530, C539, C550, C555, C558, C562, C572, C577, C586, C595, C601, C610, C625, C628, C631, C646, C657, C659, C672, C679, C681, C684, C689, C698, C713, C732, C733, C751, C753, C772, C780, C792, C680, C799, C810, C813, C815, C823, C840, C852, C861, C880, C552, C862, C888, C811, C915, C942, C966, C968, C974, C980, C983, C1014, C1021, C1047, C1059, C1061, C1063, C814, C1096, C1099, C1075, C1130, C1145, C1159, C1101, C1200, C1201, C1227, C1243, C1266, C1267, C1281, C1301, C1321, C1340, C1352, C1365, C1378, C1355, C1380, C1419, C1434, C1448, C1461, C1471, C1482, C1491, C1499, C1501, C1435, C1530, C1540, C1551, C1559, C1566, C1569, C1570]

theorem FS : (S1392 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 179 S1392 = (5808 : Int) :=
  (congrArg (det LibInt.intR 179) FS).trans
    ((det_tri LibInt.intR 179 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 179 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 179 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 5808 ≠ 0. -/
theorem det_minor : det LibInt.intR 179 S0 = (5808 : Int) := (t1392).trans final

theorem det_ne : det LibInt.intR 179 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiS89

#print axioms BianchiS89.FS
#print axioms BianchiS89.final
#print axioms BianchiS89.det_minor
#print axioms BianchiS89.det_ne
