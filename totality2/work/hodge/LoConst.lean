/-
  hodge/LoConst.lean — HODGE goal HC-T1c-e4f (one constant for all depths): hodge/LoBracket.bracket_scaled bounds
  P·|X|² by 32·P(hi − lo) + 32|u|²; with the bisection width P(hi − lo) ≤ W₀ (hodge/Bisect.bis_width) this is
  P·|X|² ≤ K for the single constant K = 32W₀ + 32|u|², as hodge/LoCase.lo_case asks.
    lo_const    the statement
  Lean 4 core plus lib/RatField, hodge/P1OctBox. Proofs by hand.
-/
import hodge.P1OctBox

namespace LoConst
open LibRat LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

/-- **Replacing the scaled width by its bound.** -/
theorem lo_const (P w W0 U X : Q)
    (hb : ratPos.nn (A (A (M (M q2 (M q2 (M q2 (M q2 q2)))) (M P w)) (M (M q2 (M q2 (M q2 (M q2 q2)))) U)) (N (M P X))))
    (hw : ratPos.nn (A W0 (N (M P w)))) :
    ratPos.nn (A (A (M (M q2 (M q2 (M q2 (M q2 q2)))) W0) (M (M q2 (M q2 (M q2 (M q2 q2)))) U)) (N (M P X))) := by
  have two_nn : ratPos.nn q2 := ratPos.nn_add _ _ P1OctBox.one_nn P1OctBox.one_nn
  have c32 : ratPos.nn (M q2 (M q2 (M q2 (M q2 q2)))) :=
    ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ two_nn two_nn)))
  have e : A (A (M (M q2 (M q2 (M q2 (M q2 q2)))) W0) (M (M q2 (M q2 (M q2 (M q2 q2)))) U)) (N (M P X))
      = A (A (A (M (M q2 (M q2 (M q2 (M q2 q2)))) (M P w)) (M (M q2 (M q2 (M q2 (M q2 q2)))) U)) (N (M P X)))
        (M (M q2 (M q2 (M q2 (M q2 q2)))) (A W0 (N (M P w)))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hb (ratPos.nn_mul _ _ c32 hw)

end LoConst

#print axioms LoConst.lo_const
