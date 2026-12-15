/-
  hodge/LoHalf.lean — HODGE goal HC-T1c-f2c (ix) (lower/lower injectivity, the remaining hypotheses of
  hodge/LoGlue): for q = m v with |v|₁ = 1 and D = m²|v|² + 1 − m,
    d_half    2D − 1 >= 0  (2|v|² >= (|v1| + |v2|)² = 1, so 2D − 1 >= m² − 2m + 1 = (1 − m)²)
    lo_form   the lower chart line loL q m of hodge/P1OctMap is [2m conj q : 2D], the form used by LoGlue
  Lean 4 core plus hodge/LoPolar, hodge/P1OctMap. Proofs by hand.
-/
import hodge.LoPolar
import hodge.P1OctMap

namespace LoHalf
open Open.HodgeF LibRat Open.RQ P1OctMap LibRing QAbs LoPolar

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- 2|v|² >= 1 when |v|₁ = 1. -/
theorem two_sq (v1 v2 : Q) (hv : A (absQ v1) (absQ v2) = ratR.one) :
    ratPos.nn (A (M T2 (A (M v1 v1) (M v2 v2))) (N ratR.one)) := by
  have e1 : M (absQ v1) (absQ v1) = M v1 v1 := abs_sq v1
  have e2 : M (absQ v2) (absQ v2) = M v2 v2 := abs_sq v2
  rw [← e1, ← e2]
  generalize absQ v1 = a at hv
  generalize absQ v2 = b at hv
  have e : A (M T2 (A (M a a) (M b b))) (N ratR.one)
      = A (M (A a (N b)) (A a (N b))) (M (A ratR.one (A a b)) (A (A a b) (N ratR.one))) := by lib_ring
  rw [e, hv]
  exact nn_eq _ (M (A a (N b)) (A a (N b))) (by lib_ring) (ratPos.nn_sq _)

/-- **2D − 1 >= 0.** -/
theorem d_half (m v1 v2 D : Q) (hv : A (absQ v1) (absQ v2) = ratR.one) (eD : D = (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m))) :
    ratPos.nn (A (A D D) (N ratR.one)) := by
  rw [eD]
  have h := two_sq v1 v2 hv
  generalize A (M v1 v1) (M v2 v2) = S at h ⊢
  exact nn_eq _ (A (M (M m m) (A (M T2 S) (N ratR.one))) (M (A ratR.one (N m)) (A ratR.one (N m)))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq m) h) (ratPos.nn_sq _))

/-- **The lower chart line in the form of hodge/LoGlue.** -/
theorem lo_form (m v1 v2 : Q) :
    loL (M m v1, M m v2) m = [gscale (M T2 m) (gconj (M m v1, M m v2)), (A (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)) (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)), zeroQ)] := by
  have e2 : subQ (addQ (addQ (gnorm2 (M m v1, M m v2)) (gnorm2 (M m v1, M m v2))) (addQ oneQ oneQ)) (addQ m m)
      = A (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)) (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)) := by
    show A (A (A (A (M (M m v1) (M m v1)) (M (M m v2) (M m v2))) (A (M (M m v1) (M m v1)) (M (M m v2) (M m v2)))) (A ratR.one ratR.one)) (N (A m m)) = _
    lib_ring
  have e1 : addQ m m = M T2 m := by
    show A m m = M T2 m
    lib_ring
  show [gscale (addQ m m) (gconj (M m v1, M m v2)),
      (subQ (addQ (addQ (gnorm2 (M m v1, M m v2)) (gnorm2 (M m v1, M m v2))) (addQ oneQ oneQ)) (addQ m m), zeroQ)] = _
  rw [e2, e1]

end LoHalf

#print axioms LoHalf.two_sq
#print axioms LoHalf.d_half
#print axioms LoHalf.lo_form
