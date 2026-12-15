/-
  hodge/LoBound.lean — HODGE goal HC-T1c-f2c (vii) (lower/lower injectivity, the size hypothesis of hodge/LoGlue):
  for q = m v with |v|₁ = 1, 0 <= m <= 1 and D = m²|v|² + 1 − m, the lower-chart line
  z = [2m conj q : 2D] has |z|² = 4 m⁴ |v|² + 4 D² <= 8:
  |v|² <= (|v1| + |v2|)² = 1, m⁴ <= 1, and 0 <= D <= 1 (1 − D = m (1 − m|v|²)).
    v_sq_le     |v|² <= 1
    z_le8       the statement
  Lean 4 core plus hodge/LoPolar (nn_eq), hodge/P1OctMap (gscale). Proofs by hand.
-/
import hodge.LoPolar
import hodge.P1OctMap

namespace LoBound
open Open.HodgeF LibRat Open.RQ P1OctBox P1OctMap LibRing QAbs LoPolar

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem v_sq_le (v1 v2 : Q) (hv : A (absQ v1) (absQ v2) = ratR.one) :
    ratPos.nn (A ratR.one (N (A (M v1 v1) (M v2 v2)))) := by
  have e1 : M (absQ v1) (absQ v1) = M v1 v1 := abs_sq v1
  have e2 : M (absQ v2) (absQ v2) = M v2 v2 := abs_sq v2
  rw [← e1, ← e2]
  have e3 : ratR.one = M (A (absQ v1) (absQ v2)) (A (absQ v1) (absQ v2)) := by
    rw [hv]
    lib_ring
  rw [e3]
  have h := ratPos.nn_mul _ _ (abs_nn v1) (abs_nn v2)
  generalize absQ v1 = a at h
  generalize absQ v2 = b at h
  exact nn_eq _ (A (M a b) (M a b)) (by lib_ring) (ratPos.nn_add _ _ h h)

/-- **|z|² <= 8 on the lower chart.** -/
theorem z_le8 (m v1 v2 D : Q) (hm : ratPos.nn m) (hm1 : ratPos.nn (A ratR.one (N m)))
    (hv : A (absQ v1) (absQ v2) = ratR.one)
    (eD : D = A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)) :
    ratPos.nn (A (A (A T2 T2) (A T2 T2)) (N (A (gnorm2 (gscale (M T2 m) (gconj (M m v1, M m v2)))) (gnorm2 (A D D, zeroQ))))) := by
  have hS := v_sq_le v1 v2 hv
  have hS0 : ratPos.nn (A (M v1 v1) (M v2 v2)) := ratPos.nn_add _ _ (ratPos.nn_sq v1) (ratPos.nn_sq v2)
  have hDn : ratPos.nn D := by
    rw [eD]
    exact nn_eq _ (A (M (M m m) (A (M v1 v1) (M v2 v2))) (A ratR.one (N m))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq m) hS0) hm1)
  have h1D : ratPos.nn (A ratR.one (N D)) := by
    rw [eD]
    exact nn_eq _ (M m (A (A ratR.one (N m)) (M m (A ratR.one (N (A (M v1 v1) (M v2 v2))))))) (by lib_ring)
      (ratPos.nn_mul _ _ hm (ratPos.nn_add _ _ hm1 (ratPos.nn_mul _ _ hm hS)))
  have e : A (A (A T2 T2) (A T2 T2)) (N (A (gnorm2 (gscale (M T2 m) (gconj (M m v1, M m v2)))) (gnorm2 (A D D, zeroQ))))
      = A (A (A T2 T2) (A T2 T2)) (N (A (M (M (M T2 m) (M T2 m)) (M (M m m) (A (M v1 v1) (M v2 v2)))) (M (A D D) (A D D)))) := by
    show A (A (A T2 T2) (A T2 T2)) (N (A (A (M (M (M T2 m) (M m v1)) (M (M T2 m) (M m v1))) (M (M (M T2 m) (N (M m v2))) (M (M T2 m) (N (M m v2)))))
        (A (M (A D D) (A D D)) (M ratR.zero ratR.zero)))) = _
    lib_ring
  rw [e]
  generalize (A (M v1 v1) (M v2 v2)) = S at hS hS0 ⊢
  have hp : ratPos.nn (A (A (A ratR.one m) (M m m)) (M m (M m m))) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨1, rfl⟩ hm) (ratPos.nn_sq m))
      (ratPos.nn_mul _ _ hm (ratPos.nn_sq m))
  have h4 : ratPos.nn (A T2 T2) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨1, rfl⟩ ⟨1, rfl⟩) (ratPos.nn_add _ _ ⟨1, rfl⟩ ⟨1, rfl⟩)
  exact nn_eq _ (A (M (A T2 T2) (A (A ratR.one (N S)) (M S (M (A ratR.one (N m)) (A (A (A ratR.one m) (M m m)) (M m (M m m)))))))
      (M (A T2 T2) (M (A ratR.one (N D)) (A ratR.one D)))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h4 (ratPos.nn_add _ _ hS (ratPos.nn_mul _ _ hS0 (ratPos.nn_mul _ _ hm1 hp))))
      (ratPos.nn_mul _ _ h4 (ratPos.nn_mul _ _ h1D (ratPos.nn_add _ _ ⟨1, rfl⟩ hDn))))

end LoBound

#print axioms LoBound.v_sq_le
#print axioms LoBound.z_le8
