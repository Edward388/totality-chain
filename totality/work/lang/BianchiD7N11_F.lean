/-
  lang/BianchiD7N11_F — the triangular end of the column-operation certificate of BianchiD7N11 (certgen2.py): the final 23 × 23 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 10.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N11_0
import lang.ColCert3

namespace BianchiD7N11

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C25, C23, C27, C41, C6, C49, C55, C59, C62, C11, C56, C72, C79, C74, C81, C80, C92, C87, C94, C95, C96]

theorem FS : (S74 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 23 S74 = (10 : Int) :=
  (congrArg (det LibInt.intR 23) FS).trans
    ((det_tri LibInt.intR 23 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 23 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 23 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 10 ≠ 0. -/
theorem det_minor : det LibInt.intR 23 S0 = (10 : Int) := (t74).trans final

theorem det_ne : det LibInt.intR 23 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiD7N11
