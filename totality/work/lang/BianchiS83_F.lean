/-
  lang/BianchiS83_F — the triangular end of the column-operation certificate of BianchiS83 (certgen2.py): the final 167 × 167 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 6560.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS83_2
import lang.ColCert3

namespace BianchiS83

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C170, C173, C175, C178, C180, C182, C184, C189, C193, C196, C202, C206, C211, C214, C221, C230, C234, C236, C242, C250, C253, C256, C262, C266, C271, C274, C283, C289, C291, C293, C296, C299, C302, C304, C306, C311, C313, C316, C318, C322, C324, C328, C333, C337, C340, C346, C354, C356, C361, C365, C370, C373, C385, C390, C392, C402, C406, C409, C416, C294, C420, C427, C431, C436, C438, C446, C449, C451, C455, C459, C466, C469, C479, C487, C489, C491, C495, C500, C519, C523, C537, C543, C546, C549, C562, C564, C567, C584, C586, C594, C598, C606, C609, C610, C620, C623, C626, C630, C637, C644, C650, C656, C672, C621, C683, C693, C699, C701, C709, C716, C732, C737, C745, C748, C710, C753, C755, C616, C773, C779, C792, C807, C809, C811, C813, C830, C832, C839, C853, C869, C873, C884, C894, C911, C915, C925, C948, C950, C967, C968, C1004, C1005, C987, C1039, C1053, C1008, C1083, C1099, C1113, C1127, C1070, C1153, C1165, C1156, C1183, C1193, C1194, C1203, C1210, C1212, C1211, C1222, C1227, C1228]

theorem FS : (S1062 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 167 S1062 = (6560 : Int) :=
  (congrArg (det LibInt.intR 167) FS).trans
    ((det_tri LibInt.intR 167 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 167 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 167 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 6560 ≠ 0. -/
theorem det_minor : det LibInt.intR 167 S0 = (6560 : Int) := (t1062).trans final

theorem det_ne : det LibInt.intR 167 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiS83

#print axioms BianchiS83.FS
#print axioms BianchiS83.final
#print axioms BianchiS83.det_minor
#print axioms BianchiS83.det_ne
