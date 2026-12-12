/-
  lang/BianchiS49_F — the triangular end of the column-operation certificate of BianchiS49 (certgen2.py): the final 98 × 98 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 4608.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS49_1
import lang.ColCert3

namespace BianchiS49

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C101, C104, C106, C109, C112, C115, C117, C123, C129, C133, C135, C139, C141, C146, C130, C149, C152, C155, C160, C162, C165, C171, C175, C180, C189, C192, C194, C198, C207, C209, C218, C221, C226, C242, C259, C274, C278, C282, C284, C287, C290, C296, C280, C308, C311, C317, C319, C325, C327, C329, C332, C338, C340, C344, C352, C357, C359, C365, C263, C381, C387, C392, C401, C404, C410, C412, C418, C402, C425, C430, C437, C442, C75, C448, C451, C454, C460, C471, C474, C486, C490, C492, C502, C504, C506, C510, C516, C521, C530, C537, C541, C546, C548, C549, C536]

theorem FS : (S452 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 98 S452 = (4608 : Int) :=
  (congrArg (det LibInt.intR 98) FS).trans
    ((det_tri LibInt.intR 98 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 98 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 98 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 4608 ≠ 0. -/
theorem det_minor : det LibInt.intR 98 S0 = (4608 : Int) := (t452).trans final

theorem det_ne : det LibInt.intR 98 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiS49
