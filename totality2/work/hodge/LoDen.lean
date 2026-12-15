/-
  hodge/LoDen.lean — HODGE goal HC-T1c-f2c (lower/lower injectivity, the denominator of the lower chart): for a
  Gaussian rational q = (a1, a2) with m = |a1| + |a2| <= 1, the second entry of the lower chart line
  (hodge/P1OctMap.loL), den = 2|q|² + 2 − 2m, satisfies 1 <= den <= 2. Indeed
    den − 1 = (m − 1)² + (|a1| − |a2|)²    and    2 − den = 2|a1|(1 − |a1|) + 2|a2|(1 − |a2|).
    den_ge, den_le   the two bounds
  Lean 4 core plus hodge/QAbs. Proofs by hand.
-/
import hodge.QAbs

namespace LoDen
open LibRat Open.RQ QAbs LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- den = 2|q|² + 2 − 2m with m = |a1| + |a2|. -/
def den (a1 a2 : Q) : Q :=
  A (A (A (A (M a1 a1) (M a2 a2)) (A (M a1 a1) (M a2 a2))) T2) (N (A (A (absQ a1) (absQ a2)) (A (absQ a1) (absQ a2))))

theorem den_abs (a1 a2 : Q) : den a1 a2
    = A (A (A (A (M (absQ a1) (absQ a1)) (M (absQ a2) (absQ a2))) (A (M (absQ a1) (absQ a1)) (M (absQ a2) (absQ a2))))
        T2) (N (A (A (absQ a1) (absQ a2)) (A (absQ a1) (absQ a2)))) := by
  have e1 : M (absQ a1) (absQ a1) = M a1 a1 := abs_sq a1
  have e2 : M (absQ a2) (absQ a2) = M a2 a2 := abs_sq a2
  unfold den
  rw [e1, e2]

/-- **den >= 1.** -/
theorem den_ge (a1 a2 : Q) : ratPos.nn (A (den a1 a2) (N ratR.one)) := by
  rw [den_abs]
  generalize absQ a1 = u
  generalize absQ a2 = w
  have e : A (A (A (A (A (M u u) (M w w)) (A (M u u) (M w w))) T2) (N (A (A u w) (A u w)))) (N ratR.one)
      = A (M (A (A u w) (N ratR.one)) (A (A u w) (N ratR.one))) (M (A u (N w)) (A u (N w))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- **den <= 2** when |a1| + |a2| <= 1. -/
theorem den_le (a1 a2 : Q) (hm : ratPos.nn (A ratR.one (N (A (absQ a1) (absQ a2))))) :
    ratPos.nn (A T2 (N (den a1 a2))) := by
  rw [den_abs]
  have h1 := abs_nn a1
  have h2 := abs_nn a2
  revert hm h1 h2
  generalize absQ a1 = u
  generalize absQ a2 = w
  intro hm h1 h2
  have e : A T2 (N (A (A (A (A (M u u) (M w w)) (A (M u u) (M w w))) T2) (N (A (A u w) (A u w)))))
      = A (M T2 (M u (A (A ratR.one (N (A u w))) w))) (M T2 (M w (A (A ratR.one (N (A u w))) u))) := by lib_ring
  rw [e]
  have t2 : ratPos.nn T2 := ratPos.nn_add _ _ ⟨1, rfl⟩ ⟨1, rfl⟩
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ h1 (ratPos.nn_add _ _ hm h2)))
    (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ h2 (ratPos.nn_add _ _ hm h1)))

end LoDen

#print axioms LoDen.den
#print axioms LoDen.den_abs
#print axioms LoDen.den_ge
#print axioms LoDen.den_le
