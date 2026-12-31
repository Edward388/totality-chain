/-
  lang/BianchiS73_F — the triangular end of the column-operation certificate of BianchiS73 (certgen2.py): the final 147 × 147 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -49248.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS73_2
import lang.ColCert3

namespace BianchiS73

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C150, C153, C155, C158, C160, C162, C164, C170, C174, C177, C182, C187, C193, C196, C201, C208, C210, C213, C219, C222, C224, C231, C236, C238, C241, C243, C248, C253, C211, C262, C268, C209, C272, C278, C283, C285, C288, C296, C300, C304, C308, C316, C319, C322, C325, C330, C333, C335, C339, C342, C349, C354, C360, C370, C374, C376, C381, C324, C393, C406, C426, C427, C449, C453, C455, C461, C463, C466, C469, C472, C480, C487, C497, C500, C503, C506, C508, C515, C520, C524, C537, C539, C542, C553, C575, C593, C595, C611, C91, C644, C646, C663, C669, C690, C695, C703, C716, C718, C721, C739, C746, C748, C760, C762, C774, C779, C751, C795, C801, C811, C813, C817, C820, C827, C834, C840, C842, C850, C121, C853, C858, C865, C873, C881, C892, C900, C894, C916, C931, C918, C947, C956, C966, C974, C921, C981, C987, C993, C999, C1005, C1019, C1020, C1026, C1027]

theorem FS : (S881 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 147 S881 = (-49248 : Int) :=
  (congrArg (det LibInt.intR 147) FS).trans
    ((det_tri LibInt.intR 147 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 147 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 147 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -49248 ≠ 0. -/
theorem det_minor : det LibInt.intR 147 S0 = (-49248 : Int) := (t881).trans final

theorem det_ne : det LibInt.intR 147 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiS73

#print axioms BianchiS73.FS
#print axioms BianchiS73.final
#print axioms BianchiS73.det_minor
#print axioms BianchiS73.det_ne
