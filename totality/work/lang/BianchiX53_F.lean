/-
  lang/BianchiX53_F — the triangular end of the column-operation certificate of BianchiX53 (certgen2.py): the final 163 × 163 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 104.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiX53_2
import lang.ColCert3

namespace BianchiX53

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C163, C165, C5, C169, C171, C173, C175, C177, C179, C181, C183, C188, C190, C192, C195, C198, C203, C208, C210, C218, C221, C224, C232, C236, C241, C245, C250, C256, C259, C262, C265, C270, C274, C279, C286, C298, C301, C304, C307, C315, C320, C322, C328, C331, C334, C337, C342, C349, C351, C357, C369, C375, C377, C380, C383, C386, C391, C405, C413, C420, C423, C426, C431, C439, C444, C449, C453, C456, C471, C474, C480, C486, C501, C504, C513, C523, C536, C541, C546, C551, C553, C555, C561, C567, C572, C581, C586, C588, C593, C597, C610, C612, C616, C618, C623, C626, C633, C640, C652, C658, C663, C668, C676, C682, C599, C701, C707, C712, C714, C718, C732, C740, C748, C754, C756, C759, C763, C780, C796, C809, C822, C824, C828, C834, C841, C847, C850, C861, C868, C873, C741, C886, C889, C894, C904, C906, C917, C923, C927, C929, C938, C951, C959, C952, C961, C972, C966, C981, C975, C995, C998, C1002, C1004, C990, C1006, C1010, C1011, C1016, C1019, C1020]

theorem FS : (S858 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 163 S858 = (104 : Int) :=
  (congrArg (det LibInt.intR 163) FS).trans
    ((det_tri LibInt.intR 163 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 163 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 163 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 104 ≠ 0. -/
theorem det_minor : det LibInt.intR 163 S0 = (104 : Int) := (t858).trans final

theorem det_ne : det LibInt.intR 163 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiX53

#print axioms BianchiX53.FS
#print axioms BianchiX53.final
#print axioms BianchiX53.det_minor
#print axioms BianchiX53.det_ne
