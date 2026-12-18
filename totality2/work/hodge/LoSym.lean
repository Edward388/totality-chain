/-
  hodge/LoSym.lean — HODGE goal HC-T1c-f2c (xi) (lower/lower injectivity, the other order): hodge/LoGlue.lo_glue
  needs m >= m' and the angle hypothesis for the pair (point of m, point of m'). When the angle hypothesis comes in
  the other order, the cross terms of hodge/LoAng change sign, |−Y| = |Y|, and the same bound follows.
    abs_neg      |−x| = |x|
    lo_glue'     lo_glue with the angle hypothesis in the other order
  Lean 4 core plus hodge/LoGlue. Proofs by hand.
-/
import hodge.LoGlue

namespace LoSym
open Open.HodgeF LibRat Open.RQ P1OctBox P1OctMap LibRing AngleW QAbs LoClamp LoGlue

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem abs_neg (x : Q) : absQ (N x) = absQ x := by
  cases abs_cases x with
  | inl p =>
    rw [LoPolar.abs_of_np (N x) (nn_eq _ x (by lib_ring) p.2), p.1]
    lib_ring
  | inr p =>
    rw [LoPolar.abs_of_nn (N x) p.2, p.1]

/-- **The same with the angle hypothesis in the other order.** -/
theorem lo_glue' (m m' v1 v2 w1 w2 D D' f : Q) (hf : ratPos.nn f)
    (hm' : ratPos.nn m') (hmm : ratPos.nn (A m (N m'))) (hm1 : ratPos.nn (A ratR.one (N m)))
    (hv : A (absQ v1) (absQ v2) = ratR.one) (hw : A (absQ w1) (absQ w2) = ratR.one)
    (eD : D = A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m))
    (eD' : D' = A (A (M (M m' m') (A (M w1 w1) (M w2 w2))) ratR.one) (N m'))
    (hD : ratPos.nn (A (A D D) (N ratR.one))) (hD' : ratPos.nn (A (A D' D') (N ratR.one)))
    (hz8 : ratPos.nn (A (A (A T2 T2) (A T2 T2)) (N (A (gnorm2 (gscale (M T2 m) (gconj (M m v1, M m v2)))) (gnorm2 (A D D, zeroQ))))))
    (hw8 : ratPos.nn (A (A (A T2 T2) (A T2 T2)) (N (A (gnorm2 (gscale (M T2 m') (gconj (M m' w1, M m' w2)))) (gnorm2 (A D' D', zeroQ))))))
    (h : AngleLeN [gscale (M T2 m') (gconj (M m' w1, M m' w2)), (A D' D', zeroQ)]
      [gscale (M T2 m) (gconj (M m v1, M m v2)), (A D D, zeroQ)] f) :
    ratPos.nn (A (M (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2)) f) (N (M (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))) (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2)))))))) := by
  have h1 := LoAng.lo_ang (M T2 m') (M m' w1) (M m' w2) (A D' D') (M T2 m) (M m v1) (M m v2) (A D D) f hw8 hz8 h
  have h2 := LoInj.lo_inj m m' v1 v2 w1 w2 D D' hm' hmm hm1 hv hw eD eD' hD hD'
  have t2 : ratPos.nn T2 := ratPos.nn_add _ _ ⟨1, rfl⟩ ⟨1, rfl⟩
  have h4 : ratPos.nn (A T2 T2) := ratPos.nn_add _ _ t2 t2
  have eY1 : (A (M (M (M T2 m') (M m' w1)) (A D D)) (N (M (M (M T2 m) (M m v1)) (A D' D')))) = N (M (A T2 T2) (A (M (M (M m m) D') v1) (N (M (M (M m' m') D) w1)))) := by lib_ring
  have eY2 : (A (M (M (M T2 m') (M m' w2)) (A D D)) (N (M (M (M T2 m) (M m v2)) (A D' D')))) = N (M (A T2 T2) (A (M (M (M m m) D') v2) (N (M (M (M m' m') D) w2)))) := by lib_ring
  rw [eY1, eY2, abs_neg, abs_neg, LoPolar.abs_scale _ _ h4, LoPolar.abs_scale _ _ h4] at h1
  have x1n := abs_nn (A (M (M (M m m) D') v1) (N (M (M (M m' m') D) w1)))
  have x2n := abs_nn (A (M (M (M m m) D') v2) (N (M (M (M m' m') D) w2)))
  generalize absQ (A (M (M (M m m) D') v1) (N (M (M (M m' m') D) w1))) = x1 at h1 h2 x1n
  generalize absQ (A (M (M (M m m) D') v2) (N (M (M (M m' m') D) w2))) = x2 at h1 h2 x2n
  generalize M (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))) (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))) = dd at h2 ⊢
  have hX := ratPos.nn_add _ _ x1n x2n
  have h16 : ratPos.nn (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) := ratPos.nn_add _ _ (ratPos.nn_add _ _ h4 h4) (ratPos.nn_add _ _ h4 h4)
  have hsq : ratPos.nn (A (M (A f f) (A f f)) (N (M (A x1 x2) (A x1 x2)))) :=
    cancel_pos (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) _ h16 (ne_zero_num _ 15 rfl) (nn_eq _ _ (by lib_ring) h1)
  have hr := root_le (A f f) (A x1 x2) (ratPos.nn_add _ _ hf hf) hX hsq
  exact nn_eq _ (A (M (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A f f) (N (A x1 x2)))) (A (M (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A x1 x2)) (N dd))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ h16 h16) t2) hr) h2)

end LoSym

#print axioms LoSym.abs_neg
#print axioms LoSym.lo_glue'
