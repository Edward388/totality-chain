/-
  hodge/LoGlue.lean — HODGE goal HC-T1c-f2c (vi) (lower/lower injectivity, the angle bound): for two points of the
  lower chart in polar form q = m v, q' = m' w (|v|₁ = |w|₁ = 1, 0 <= m' <= m <= 1, D = m²|v|² + 1 − m,
  2D >= 1), whose lines z = [2m conj q : 2D], w = [2m' conj q' : 2D'] (hodge/P1OctMap.loL) have |z|², |w|² <= 8 and
  make an angle at most f (AngleLeN, f >= 0),
      |q − q'|₁² <= 68 f.
  hodge/LoAng gives (|Y1| + |Y2|)² <= 64 f² with Y_i = 4 (m² D' v_i − m'² D w_i), so the cross term X of
  hodge/LoInj has X² <= 4 f², X <= 2 f (root_le), and LoInj gives |q − q'|₁² <= 34 X <= 68 f.
    nn_eq, ne_zero_num, root_le (a, b >= 0, a² >= b² ⇒ a >= b; lib/RatField trichotomy and no zero divisors)
    lo_glue      the statement
  Lean 4 core plus hodge/LoAng, hodge/LoInj, hodge/LoPolar. Proofs by hand.
-/
import hodge.LoAng
import hodge.LoInj
import hodge.LoPolar

namespace LoGlue
open Open.HodgeF LibRat Open.RQ P1OctBox P1OctMap LibRing AngleW QAbs LoClamp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

theorem ne_zero_num (x : Q) (k : Nat) (hx : x.num = Int.ofNat (k + 1)) : x ≠ zeroQ := by
  intro h0
  have h' := congrArg Q.num h0
  rw [hx] at h'
  have e0 : (zeroQ).num = 0 := rfl
  rw [e0] at h'
  exact Int.noConfusion h' (fun h'' => Nat.noConfusion h'')

/-- a, b >= 0 and a² >= b² ⇒ a >= b. -/
theorem root_le (a b : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) (h : ratPos.nn (A (M a a) (N (M b b)))) :
    ratPos.nn (A a (N b)) := by
  cases rat_total (A a (N b)) with
  | inl p => exact p
  | inr p =>
    have q1 : ratPos.nn (N (A (M a a) (N (M b b)))) :=
      nn_eq _ (M (N (A a (N b))) (A a b)) (by lib_ring) (ratPos.nn_mul _ _ p (ratPos.nn_add _ _ ha hb))
    have z := rat_antisymm _ h q1
    have ez : M (A a (N b)) (A a b) = A (M a a) (N (M b b)) := by lib_ring
    cases rat_noZD _ _ (ez.trans z) with
    | inl e =>
      rw [e]
      exact ⟨0, rfl⟩
    | inr e =>
      have na : ratPos.nn (N a) := by
        have t : N a = A b (N (A a b)) := by lib_ring
        rw [t, e]
        exact nn_eq _ b (by lib_ring) hb
      have nb : ratPos.nn (N b) := by
        have t : N b = A a (N (A a b)) := by lib_ring
        rw [t, e]
        exact nn_eq _ a (by lib_ring) ha
      have a0 := rat_antisymm a ha na
      have b0 := rat_antisymm b hb nb
      rw [a0, b0]
      exact ⟨0, rfl⟩

/-- **Lower/lower injectivity from the angle**: |q − q'|₁² <= 68 f. -/
theorem lo_glue (m m' v1 v2 w1 w2 D D' f : Q) (hf : ratPos.nn f)
    (hm' : ratPos.nn m') (hmm : ratPos.nn (A m (N m'))) (hm1 : ratPos.nn (A ratR.one (N m)))
    (hv : A (absQ v1) (absQ v2) = ratR.one) (hw : A (absQ w1) (absQ w2) = ratR.one)
    (eD : D = A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m))
    (eD' : D' = A (A (M (M m' m') (A (M w1 w1) (M w2 w2))) ratR.one) (N m'))
    (hD : ratPos.nn (A (A D D) (N ratR.one))) (hD' : ratPos.nn (A (A D' D') (N ratR.one)))
    (hz8 : ratPos.nn (A (A (A T2 T2) (A T2 T2)) (N (A (gnorm2 (gscale (M T2 m) (gconj (M m v1, M m v2)))) (gnorm2 (A D D, zeroQ))))))
    (hw8 : ratPos.nn (A (A (A T2 T2) (A T2 T2)) (N (A (gnorm2 (gscale (M T2 m') (gconj (M m' w1, M m' w2)))) (gnorm2 (A D' D', zeroQ))))))
    (h : AngleLeN [gscale (M T2 m) (gconj (M m v1, M m v2)), (A D D, zeroQ)]
      [gscale (M T2 m') (gconj (M m' w1, M m' w2)), (A D' D', zeroQ)] f) :
    ratPos.nn (A (M (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2)) f) (N (M (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))) (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2)))))))) := by
  have h1 := LoAng.lo_ang (M T2 m) (M m v1) (M m v2) (A D D) (M T2 m') (M m' w1) (M m' w2) (A D' D') f hz8 hw8 h
  have h2 := LoInj.lo_inj m m' v1 v2 w1 w2 D D' hm' hmm hm1 hv hw eD eD' hD hD'
  have t2 : ratPos.nn T2 := ratPos.nn_add _ _ ⟨1, rfl⟩ ⟨1, rfl⟩
  have h4 : ratPos.nn (A T2 T2) := ratPos.nn_add _ _ t2 t2
  have eY1 : (A (M (M (M T2 m) (M m v1)) (A D' D')) (N (M (M (M T2 m') (M m' w1)) (A D D)))) = M (A T2 T2) (A (M (M (M m m) D') v1) (N (M (M (M m' m') D) w1))) := by lib_ring
  have eY2 : (A (M (M (M T2 m) (M m v2)) (A D' D')) (N (M (M (M T2 m') (M m' w2)) (A D D)))) = M (A T2 T2) (A (M (M (M m m) D') v2) (N (M (M (M m' m') D) w2))) := by lib_ring
  rw [eY1, eY2, LoPolar.abs_scale _ _ h4, LoPolar.abs_scale _ _ h4] at h1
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

end LoGlue

#print axioms LoGlue.nn_eq
#print axioms LoGlue.ne_zero_num
#print axioms LoGlue.root_le
#print axioms LoGlue.lo_glue
