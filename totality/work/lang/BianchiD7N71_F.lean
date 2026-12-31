/-
  lang/BianchiD7N71_F — the triangular end of the column-operation certificate of BianchiD7N71 (certgen2.py): the final 143 × 143 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 105.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N71_2
import lang.ColCert3

namespace BianchiD7N71

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C144, C143, C152, C158, C160, C166, C168, C170, C173, C179, C181, C185, C189, C198, C201, C208, C210, C220, C230, C236, C239, C247, C250, C257, C26, C272, C274, C280, C284, C292, C298, C305, C309, C311, C317, C327, C333, C286, C350, C356, C366, C43, C377, C385, C388, C393, C396, C402, C411, C422, C435, C444, C452, C455, C463, C469, C476, C480, C485, C488, C491, C494, C501, C509, C519, C530, C533, C539, C553, C445, C572, C576, C578, C581, C583, C597, C603, C611, C628, C640, C654, C657, C679, C713, C715, C729, C747, C761, C772, C792, C798, C814, C835, C847, C849, C851, C868, C894, C904, C916, C935, C943, C965, C969, C971, C975, C978, C991, C1002, C1004, C1006, C1015, C905, C1057, C1071, C1072, C1100, C1074, C1126, C1142, C1153, C1170, C1184, C1196, C1198, C1197, C1215, C1230, C1239, C1248, C1260, C1265, C1251, C1280, C1288, C1295, C1307, C1312, C1314, C1317, C1318]

theorem FS : (S1176 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 143 S1176 = (105 : Int) :=
  (congrArg (det LibInt.intR 143) FS).trans
    ((det_tri LibInt.intR 143 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 143 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 143 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 105 ≠ 0. -/
theorem det_minor : det LibInt.intR 143 S0 = (105 : Int) := (t1176).trans final

theorem det_ne : det LibInt.intR 143 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiD7N71

#print axioms BianchiD7N71.FS
#print axioms BianchiD7N71.final
#print axioms BianchiD7N71.det_minor
#print axioms BianchiD7N71.det_ne
