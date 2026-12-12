/-
  hodge/LoClampS.lean — HODGE goal HC-T1c-e4f (onto, lower case, clamped branch scaled): from the clamped-end bound
  |W|² ≤ 2ι² (hodge/LoClamp.clamp) and the direction error P²ι² ≤ 4U (hodge/LoDir6.lo_dir, P = 2^k ≥ 1):
    P·|W|² ≤ 8U.
    clamp_scaled   the statement (2 written as 1 + 1)
  Lean 4 core plus hodge/P1OctBox. Proofs by hand.
-/
import hodge.P1OctBox

namespace LoClampS
open LibRat LibRing P1OctBox

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

/-- **The clamped branch scaled by P = 2^k.** -/
theorem clamp_scaled (P W I0 U : Q) (hP : ratPos.nn (A P (N ratR.one)))
    (hW : ratPos.nn (A (A (M I0 I0) (M I0 I0)) (N W)))
    (hι : ratPos.nn (A (M (M q2 q2) U) (N (M (M P P) (M I0 I0))))) :
    ratPos.nn (A (M (M q2 (M q2 q2)) U) (N (M P W))) := by
  have hPn : ratPos.nn P := by
    have e : P = A (A P (N ratR.one)) ratR.one := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hP one_nn
  have two_nn : ratPos.nn q2 := ratPos.nn_add _ _ one_nn one_nn
  have e : A (M (M q2 (M q2 q2)) U) (N (M P W))
      = A (A (M P (A (A (M I0 I0) (M I0 I0)) (N W))) (M q2 (A (M (M q2 q2) U) (N (M (M P P) (M I0 I0))))))
          (M q2 (M (M (M I0 I0) P) (A P (N ratR.one)))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hPn hW) (ratPos.nn_mul _ _ two_nn hι))
    (ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq I0) hPn) hP))

end LoClampS

#print axioms LoClampS.clamp_scaled
