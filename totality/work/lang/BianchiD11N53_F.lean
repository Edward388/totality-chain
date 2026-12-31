/-
  lang/BianchiD11N53_F — the triangular end of the column-operation certificate of BianchiD11N53 (certgen2.py): the final 107 × 107 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -13312.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N53_2
import lang.ColCert3

namespace BianchiD11N53

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C108, C107, C124, C131, C133, C142, C145, C149, C152, C162, C165, C172, C182, C192, C194, C200, C206, C220, C223, C225, C230, C239, C245, C256, C258, C270, C272, C195, C276, C282, C293, C312, C319, C322, C325, C332, C337, C339, C349, C362, C374, C386, C398, C411, C431, C449, C466, C485, C493, C513, C545, C574, C594, C617, C620, C626, C629, C651, C653, C658, C618, C714, C716, C741, C754, C766, C769, C787, C801, C811, C821, C841, C861, C882, C898, C862, C934, C940, C942, C915, C949, C945, C963, C965, C979, C996, C941, C998, C1028, C1039, C1046, C1057, C1066, C1079, C1089, C1090, C1105, C1118, C1129, C1136, C1146, C1152, C1156, C1163, C1164]

theorem FS : (S1058 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 107 S1058 = (-13312 : Int) :=
  (congrArg (det LibInt.intR 107) FS).trans
    ((det_tri LibInt.intR 107 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 107 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 107 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -13312 ≠ 0. -/
theorem det_minor : det LibInt.intR 107 S0 = (-13312 : Int) := (t1058).trans final

theorem det_ne : det LibInt.intR 107 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD11N53

#print axioms BianchiD11N53.FS
#print axioms BianchiD11N53.final
#print axioms BianchiD11N53.det_minor
#print axioms BianchiD11N53.det_ne
