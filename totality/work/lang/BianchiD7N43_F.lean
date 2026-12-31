/-
  lang/BianchiD7N43_F — the triangular end of the column-operation certificate of BianchiD7N43 (certgen2.py): the final 87 × 87 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -105.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N43_1
import lang.ColCert3

namespace BianchiD7N43

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C88, C87, C96, C100, C103, C109, C111, C113, C116, C123, C126, C130, C133, C140, C142, C149, C154, C19, C161, C167, C169, C178, C181, C193, C196, C211, C214, C225, C229, C235, C239, C250, C253, C269, C275, C278, C281, C293, C297, C305, C319, C203, C331, C336, C345, C352, C364, C373, C389, C392, C400, C408, C409, C428, C445, C446, C459, C466, C474, C491, C498, C500, C513, C515, C477, C514, C540, C542, C519, C544, C561, C555, C572, C575, C579, C588, C598, C600, C606, C622, C628, C631, C636, C641, C642]

theorem FS : (S556 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 87 S556 = (-105 : Int) :=
  (congrArg (det LibInt.intR 87) FS).trans
    ((det_tri LibInt.intR 87 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 87 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 87 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -105 ≠ 0. -/
theorem det_minor : det LibInt.intR 87 S0 = (-105 : Int) := (t556).trans final

theorem det_ne : det LibInt.intR 87 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD7N43

#print axioms BianchiD7N43.FS
#print axioms BianchiD7N43.final
#print axioms BianchiD7N43.det_minor
#print axioms BianchiD7N43.det_ne
