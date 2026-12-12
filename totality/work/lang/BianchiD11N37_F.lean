/-
  lang/BianchiD11N37_F — the triangular end of the column-operation certificate of BianchiD11N37 (certgen2.py): the final 75 × 75 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -162.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N37_1
import lang.ColCert3

namespace BianchiD11N37

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C76, C75, C92, C99, C6, C108, C110, C112, C109, C118, C120, C124, C131, C139, C16, C17, C151, C164, C166, C172, C176, C173, C177, C192, C209, C215, C219, C221, C228, C230, C239, C253, C266, C269, C275, C278, C289, C306, C313, C316, C329, C317, C348, C361, C370, C376, C332, C378, C405, C420, C52, C434, C436, C438, C445, C460, C474, C477, C490, C492, C480, C508, C514, C515, C523, C524, C518, C533, C525, C542, C548, C552, C553]

theorem FS : (S479 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 75 S479 = (-162 : Int) :=
  (congrArg (det LibInt.intR 75) FS).trans
    ((det_tri LibInt.intR 75 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 75 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 75 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -162 ≠ 0. -/
theorem det_minor : det LibInt.intR 75 S0 = (-162 : Int) := (t479).trans final

theorem det_ne : det LibInt.intR 75 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiD11N37
