/-
  lang/BianchiS11_F — the triangular end of the column-operation certificate of BianchiS11 (certgen2.py): the final 23 × 23 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 15.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS11_0
import lang.ColCert3

namespace BianchiS11

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C27, C32, C34, C40, C43, C41, C49, C57, C61, C65, C51, C72, C73, C79, C80, C81, C76, C92, C98, C99]

theorem FS : (S77 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 23 S77 = (15 : Int) :=
  (congrArg (det LibInt.intR 23) FS).trans
    ((det_tri LibInt.intR 23 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 23 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 23 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 15 ≠ 0. -/
theorem det_minor : det LibInt.intR 23 S0 = (15 : Int) := (t77).trans final

theorem det_ne : det LibInt.intR 23 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiS11
