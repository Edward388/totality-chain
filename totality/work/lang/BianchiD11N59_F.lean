/-
  lang/BianchiD11N59_F — the triangular end of the column-operation certificate of BianchiD11N59 (certgen2.py): the final 119 × 119 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 522.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N59_3
import lang.ColCert3

namespace BianchiD11N59

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C120, C119, C135, C141, C143, C152, C154, C156, C160, C176, C178, C181, C186, C194, C203, C211, C215, C217, C224, C228, C240, C242, C246, C249, C258, C260, C262, C265, C271, C284, C288, C299, C302, C308, C313, C320, C322, C329, C331, C337, C349, C360, C372, C383, C390, C398, C401, C409, C315, C429, C430, C459, C468, C486, C507, C510, C512, C533, C559, C568, C576, C582, C599, C606, C623, C137, C659, C663, C666, C680, C692, C714, C728, C743, C769, C789, C811, C770, C813, C861, C863, C891, C893, C919, C948, C963, C923, C965, C997, C999, C1002, C1025, C1027, C1051, C1075, C1096, C1078, C1130, C1159, C1160, C1171, C1215, C1224, C1228, C1242, C1231, C1264, C1296, C1305, C1321, C1323, C1349, C1363, C1377, C1387, C1389, C1390]

theorem FS : (S1272 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 119 S1272 = (522 : Int) :=
  (congrArg (det LibInt.intR 119) FS).trans
    ((det_tri LibInt.intR 119 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 119 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 119 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 522 ≠ 0. -/
theorem det_minor : det LibInt.intR 119 S0 = (522 : Int) := (t1272).trans final

theorem det_ne : det LibInt.intR 119 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiD11N59

#print axioms BianchiD11N59.FS
#print axioms BianchiD11N59.final
#print axioms BianchiD11N59.det_minor
#print axioms BianchiD11N59.det_ne
