/-
  lang/BianchiS17_F — the triangular end of the column-operation certificate of BianchiS17 (certgen2.py): the final 35 × 35 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 64.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS17_0
import lang.ColCert3

namespace BianchiS17

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C38, C41, C43, C47, C50, C54, C59, C61, C44, C64, C69, C74, C77, C79, C83, C85, C62, C92, C94, C97, C102, C105, C109, C114, C116, C119, C123, C120, C132, C134, C135, C136]

theorem FS : (S102 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 35 S102 = (64 : Int) :=
  (congrArg (det LibInt.intR 35) FS).trans
    ((det_tri LibInt.intR 35 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 35 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 35 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 64 ≠ 0. -/
theorem det_minor : det LibInt.intR 35 S0 = (64 : Int) := (t102).trans final

theorem det_ne : det LibInt.intR 35 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiS17
