/-
  lang/BianchiD7N37_F — the triangular end of the column-operation certificate of BianchiD7N37 (certgen2.py): the final 75 × 75 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 288.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N37_1
import lang.ColCert3

namespace BianchiD7N37

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C76, C75, C84, C88, C90, C97, C100, C104, C107, C113, C115, C121, C124, C127, C130, C135, C137, C145, C108, C149, C159, C162, C164, C177, C180, C189, C191, C204, C215, C223, C228, C234, C238, C250, C260, C262, C278, C282, C290, C297, C299, C306, C308, C311, C320, C322, C327, C332, C337, C340, C338, C352, C360, C371, C385, C387, C394, C373, C418, C421, C433, C443, C451, C458, C460, C454, C467, C472, C477, C482, C488, C489, C490]

theorem FS : (S416 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 75 S416 = (288 : Int) :=
  (congrArg (det LibInt.intR 75) FS).trans
    ((det_tri LibInt.intR 75 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 75 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 75 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 288 ≠ 0. -/
theorem det_minor : det LibInt.intR 75 S0 = (288 : Int) := (t416).trans final

theorem det_ne : det LibInt.intR 75 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiD7N37
