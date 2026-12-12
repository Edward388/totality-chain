/-
  lang/BianchiS49H_3_1_1 — rows 100..100 of T_ℓ − (-2), ℓ = (3, 1), on Hom(Γ₀(π), ℤ) (heckecusp.py).
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS49H_V

namespace BianchiS49

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
def T3_1_1 : List (List Int) := [[(-12 : Int), (-2 : Int), 2, 0, 0, (-1 : Int), 1, (-2 : Int), (-1 : Int), 0, (-2 : Int), 2, (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), 1, 0, 0, (-1 : Int), 0, (-1 : Int), 0, 0, 0, (-2 : Int), 1, 1, (-1 : Int), (-1 : Int), (-1 : Int), 1, (-1 : Int), 1, 0, (-1 : Int), (-1 : Int), 0, 0, 2, (-1 : Int), 2, (-1 : Int), 2, 0, 0, 1, 0, 0, 0, (-1 : Int), 0, 0, (-1 : Int), 1, (-1 : Int), 0, 0, (-1 : Int), 0, 1, (-2 : Int), 1, 0, 0, 0, (-1 : Int), (-1 : Int), 0, 0, 0, (-2 : Int), 2, (-1 : Int), (-2 : Int), (-1 : Int), 0, 1, 0, 0, (-2 : Int), 0, 0, (-1 : Int), 0, (-1 : Int), 0, 0, (-2 : Int), (-1 : Int), 1, 0, 1, (-1 : Int), 0, 0, 0, 0, 1]]

set_option maxHeartbeats 0 in
theorem hk3_1_1 : ColCert2.Rows0 Vc T3_1_1 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) Vc T3_1_1 rfl

end BianchiS49
