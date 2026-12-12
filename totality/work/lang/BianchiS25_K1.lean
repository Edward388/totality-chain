/-
  lang/BianchiS25_K1 — rows 100..103 of the relation matrix of BianchiS25 kill V0..V1 (certgen2.py).
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS25_V

namespace BianchiS25

open DetChain DetN DetTri

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
def M1 : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, (-1 : Int), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 1, (-1 : Int)]]

set_option maxHeartbeats 0 in
theorem ker1_0 : ColCert2.Rows0 V0 M1 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) V0 M1 rfl

set_option maxHeartbeats 0 in
theorem ker1_1 : ColCert2.Rows0 V1 M1 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) V1 M1 rfl

end BianchiS25
