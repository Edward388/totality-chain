/-
  lang/BianchiS67_F — the triangular end of the column-operation certificate of BianchiS67 (certgen2.py): the final 135 × 135 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -1188.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS67_2
import lang.ColCert3

namespace BianchiS67

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C138, C141, C143, C147, C149, C151, C153, C158, C161, C166, C170, C175, C177, C180, C184, C188, C190, C197, C203, C206, C209, C214, C220, C223, C225, C230, C236, C238, C241, C248, C254, C262, C265, C275, C280, C283, C285, C289, C294, C296, C266, C207, C312, C317, C210, C320, C325, C333, C336, C338, C347, C351, C362, C365, C378, C395, C398, C400, C402, C408, C414, C418, C421, C438, C445, C449, C463, C471, C486, C493, C505, C520, C523, C531, C536, C543, C546, C556, C566, C572, C587, C604, C589, C641, C663, C643, C681, C688, C691, C700, C703, C689, C729, C746, C752, C757, C759, C769, C772, C782, C784, C786, C794, C813, C814, C832, C834, C844, C858, C845, C860, C884, C896, C897, C910, C939, C944, C946, C930, C953, C965, C966, C967, C853, C979, C987, C989, C982, C993, C996, C1002, C1003]

theorem FS : (S869 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 135 S869 = (-1188 : Int) :=
  (congrArg (det LibInt.intR 135) FS).trans
    ((det_tri LibInt.intR 135 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 135 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 135 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -1188 ≠ 0. -/
theorem det_minor : det LibInt.intR 135 S0 = (-1188 : Int) := (t869).trans final

theorem det_ne : det LibInt.intR 135 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiS67

#print axioms BianchiS67.FS
#print axioms BianchiS67.final
#print axioms BianchiS67.det_minor
#print axioms BianchiS67.det_ne
