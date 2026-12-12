/-
  lang/BianchiS3_K0 — rows 0..15 of the relation matrix of BianchiS3 kill V0..V1 (certgen2.py).
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiS3_V

namespace BianchiS3

open DetChain DetN DetTri

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
def M0 : List (List Int) := [[1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0, 0], [1, (-1 : Int), 0, 1, 2, 0, (-1 : Int), 0, 1], [0, (-1 : Int), 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0, 0], [1, 1, 0, (-1 : Int), 0, 0, 1, 2, (-1 : Int)], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0], [1, 0, 1, 0, 1, 0, 0, 0, 0], [1, 1, 0, (-1 : Int), 0, 0, 1, 2, (-1 : Int)], [0, 0, 0, 0, 0, 1, (-1 : Int), 0, 1], [0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 3, 0, 3, 0], [1, (-1 : Int), 0, 1, 2, 0, (-1 : Int), 0, 1], [0, 1, 0, 0, 0, (-1 : Int), 0, 0, (-1 : Int)]]

set_option maxHeartbeats 0 in
theorem ker0_0 : ColCert2.Rows0 V0 M0 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) V0 M0 rfl

set_option maxHeartbeats 0 in
theorem ker0_1 : ColCert2.Rows0 V1 M0 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) V1 M0 rfl

end BianchiS3
