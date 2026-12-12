/-
  lang/BianchiS43_F — the triangular end of the column-operation certificate of BianchiS43 (certgen2.py): the final 87 × 87 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 126.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS43_1
import lang.ColCert3

namespace BianchiS43

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C90, C93, C95, C99, C101, C103, C105, C110, C115, C118, C124, C129, C133, C135, C141, C146, C153, C155, C160, C168, C174, C177, C184, C193, C197, C201, C207, C213, C215, C217, C220, C34, C229, C232, C240, C250, C253, C199, C262, C268, C274, C277, C285, C300, C303, C307, C319, C323, C340, C352, C355, C363, C371, C384, C392, C398, C406, C413, C422, C430, C443, C445, C457, C466, C480, C487, C489, C499, C508, C491, C515, C518, C531, C534, C521, C544, C537, C561, C567, C573, C578, C582, C586, C587]

theorem FS : (S501 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 87 S501 = (126 : Int) :=
  (congrArg (det LibInt.intR 87) FS).trans
    ((det_tri LibInt.intR 87 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 87 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 87 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 126 ≠ 0. -/
theorem det_minor : det LibInt.intR 87 S0 = (126 : Int) := (t501).trans final

theorem det_ne : det LibInt.intR 87 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiS43
