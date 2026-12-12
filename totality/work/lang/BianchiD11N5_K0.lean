/-
  lang/BianchiD11N5_K0 — rows 0..23 of the relation matrix of BianchiD11N5 kill V0..V1 (certgen2.py).
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N5_V

namespace BianchiD11N5

open DetChain DetN DetTri

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
def M0 : List (List Int) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, (-1 : Int), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, (-1 : Int), 0, 1, 1, 0, 1, 1, 0, 2, (-1 : Int)], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, (-1 : Int), 0, 1, 2, (-1 : Int), 1, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 1, 0, 0], [1, (-1 : Int), 0, 1, 2, (-1 : Int), 1, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, (-1 : Int), 0, 0, 1], [1, (-1 : Int), 0, 1, 2, (-1 : Int), 1, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, (-1 : Int), 0, 0], [1, 1, 1, (-1 : Int), 0, 1, 1, 0, 1, 1, 0, 2, (-1 : Int)], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int)], [1, 1, 1, (-1 : Int), 0, 1, 1, 0, 1, 1, 0, 2, (-1 : Int)]]

set_option maxHeartbeats 0 in
theorem ker0_0 : ColCert2.Rows0 V0 M0 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) V0 M0 rfl

set_option maxHeartbeats 0 in
theorem ker0_1 : ColCert2.Rows0 V1 M0 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) V1 M0 rfl

end BianchiD11N5
