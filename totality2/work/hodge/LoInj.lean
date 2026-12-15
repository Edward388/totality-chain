/-
  hodge/LoInj.lean — HODGE goal HC-T1c-f2c (lower/lower injectivity, the quadratic modulus): write the lower-chart
  points as q = m v, q' = m' w with |v|₁ = |w|₁ = 1 and 0 <= m' <= m <= 1, D = m²|v|² + 1 − m, D' = m'²|w|² + 1 − m'
  with 2D, 2D' >= 1 (hodge/LoDen). The cross term of the two lines [m q : D], [m' q' : D'] is
    X = |m² D' v − m'² D w|₁,
  and the points satisfy  |q − q'|₁² <= 34 X. With α = m² D', β = m'² D and Δ = |v − w|₁:
    xs     X >= |α − β|                       (reverse triangle, |v|₁ = |w|₁ = 1)
    xa     2X >= α Δ                          (splitting α v − β w)
    xm     4X >= m² Δ                         (α >= m²/2)
    xr     9X >= (m − m')²                    (α − β = m²m'²(|w|² − |v|²) + (m − m')(m + m' − m m'))
    xd     |q − q'|₁ <= (m − m') + m' Δ
    lo_inj the statement
  Lean 4 core plus hodge/PhiInj. Proofs by hand.
-/
import hodge.PhiInj

namespace LoInj
open LibRat Open.RQ QAbs LoClamp LibRing PhiInj

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem one_nn' : ratPos.nn ratR.one := ⟨1, rfl⟩

/-- **X >= |α − β|.** -/
theorem xs (α β v1 v2 w1 w2 : Q) (hα : ratPos.nn α) (hβ : ratPos.nn β)
    (hv : A (absQ v1) (absQ v2) = ratR.one) (hw : A (absQ w1) (absQ w2) = ratR.one) :
    ratPos.nn (A (A (absQ (A (M α v1) (N (M β w1)))) (absQ (A (M α v2) (N (M β w2))))) (N (absQ (A α (N β))))) := by
  have r1 := rt α β v1 w1 hα hβ
  have r2 := rt α β v2 w2 hα hβ
  generalize absQ (A (M α v1) (N (M β w1))) = X1 at r1 ⊢
  generalize absQ (A (M α v2) (N (M β w2))) = X2 at r2 ⊢
  cases abs_cases (A α (N β)) with
  | inl h =>
    rw [h.1]
    refine nn_eq _ (A (A X1 (N (A (M α (absQ v1)) (N (M β (absQ w1)))))) (A X2 (N (A (M α (absQ v2)) (N (M β (absQ w2)))))))
      ?_ (ratPos.nn_add _ _ r1.1 r2.1)
    have e : A (A X1 X2) (N (A α (N β))) = A (A X1 X2) (N (A (M α (A (absQ v1) (absQ v2))) (N (M β (A (absQ w1) (absQ w2)))))) := by
      rw [hv, hw]
      lib_ring
    rw [e]
    lib_ring
  | inr h =>
    rw [h.1]
    refine nn_eq _ (A (A X1 (N (A (M β (absQ w1)) (N (M α (absQ v1)))))) (A X2 (N (A (M β (absQ w2)) (N (M α (absQ v2)))))))
      ?_ (ratPos.nn_add _ _ r1.2 r2.2)
    have e : A (A X1 X2) (N (N (A α (N β)))) = A (A X1 X2) (N (A (M β (A (absQ w1) (absQ w2))) (N (M α (A (absQ v1) (absQ v2)))))) := by
      rw [hv, hw]
      lib_ring
    rw [e]
    lib_ring

/-- **2X >= α Δ.** -/
theorem xa (α β v1 v2 w1 w2 : Q) (hα : ratPos.nn α) (hβ : ratPos.nn β)
    (hv : A (absQ v1) (absQ v2) = ratR.one) (hw : A (absQ w1) (absQ w2) = ratR.one) :
    ratPos.nn (A (A (A (absQ (A (M α v1) (N (M β w1)))) (absQ (A (M α v2) (N (M β w2)))))
        (A (absQ (A (M α v1) (N (M β w1)))) (absQ (A (M α v2) (N (M β w2))))))
      (N (M α (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2))))))) := by
  have s := xs α β v1 v2 w1 w2 hα hβ hv hw
  have u1 := (rt2 α β v1 w1 hα hβ).1
  have u2 := (rt2 α β v2 w2 hα hβ).1
  generalize absQ (A (M α v1) (N (M β w1))) = X1 at s u1 ⊢
  generalize absQ (A (M α v2) (N (M β w2))) = X2 at s u2 ⊢
  generalize absQ (A α (N β)) = S at s u1 u2
  refine nn_eq _ (A (A (A X1 (N (A (M α (absQ (A v1 (N w1)))) (N (M S (absQ w1))))))
      (A X2 (N (A (M α (absQ (A v2 (N w2)))) (N (M S (absQ w2))))))) (A (A X1 X2) (N S))) ?_
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ u1 u2) s)
  have e : A (A (A X1 X2) (A X1 X2)) (N (M α (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2))))))
      = A (A (A (A X1 X2) (A X1 X2)) (N (M α (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2)))))))
          (A (M S (A (absQ w1) (absQ w2))) (N S)) := by
    rw [hw]
    lib_ring
  rw [e]
  lib_ring

/-- Upper bound |a x + b y| <= a|x| + b|y| for a, b >= 0. -/
theorem ub2 (a b x y : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) :
    ratPos.nn (A (A (M a (absQ x)) (M b (absQ y))) (N (absQ (A (M a x) (M b y))))) := by
  have hx := abs_ge x
  have hy := abs_ge y
  cases abs_cases (A (M a x) (M b y)) with
  | inl h =>
    rw [h.1]
    exact nn_eq _ (A (M a (A (absQ x) (N x))) (M b (A (absQ y) (N y)))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha hx.1) (ratPos.nn_mul _ _ hb hy.1))
  | inr h =>
    rw [h.1]
    exact nn_eq _ (A (M a (A (absQ x) x)) (M b (A (absQ y) y))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha hx.2) (ratPos.nn_mul _ _ hb hy.2))

/-- **|q − q'|₁ <= (m − m') + m' Δ.** -/
theorem xd (m m' v1 v2 w1 w2 : Q) (hm' : ratPos.nn m') (hmm : ratPos.nn (A m (N m')))
    (hv : A (absQ v1) (absQ v2) = ratR.one) :
    ratPos.nn (A (A (A m (N m')) (M m' (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2))))))
      (N (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))))) := by
  have b1 := ub2 (A m (N m')) m' v1 (A v1 (N w1)) hmm hm'
  have b2 := ub2 (A m (N m')) m' v2 (A v2 (N w2)) hmm hm'
  have e1 : A (M (A m (N m')) v1) (M m' (A v1 (N w1))) = A (M m v1) (N (M m' w1)) := by lib_ring
  have e2 : A (M (A m (N m')) v2) (M m' (A v2 (N w2))) = A (M m v2) (N (M m' w2)) := by lib_ring
  rw [e1] at b1
  rw [e2] at b2
  refine nn_eq _ _ ?_ (ratPos.nn_add _ _ b1 b2)
  have e : A (A (A m (N m')) (M m' (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2))))))
      (N (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))))
      = A (A (A (M (A m (N m')) (A (absQ v1) (absQ v2))) (M m' (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2))))))
          (N (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))))) ratR.zero := by
    rw [hv]
    lib_ring
  rw [e]
  lib_ring

/-- |x + y| <= |x| + |y|. -/
theorem tri_add (x y : Q) : ratPos.nn (A (A (absQ x) (absQ y)) (N (absQ (A x y)))) := by
  have hx := abs_ge x
  have hy := abs_ge y
  cases abs_cases (A x y) with
  | inl h =>
    rw [h.1]
    exact nn_eq _ (A (A (absQ x) (N x)) (A (absQ y) (N y))) (by lib_ring) (ratPos.nn_add _ _ hx.1 hy.1)
  | inr h =>
    rw [h.1]
    exact nn_eq _ (A (A (absQ x) x) (A (absQ y) y)) (by lib_ring) (ratPos.nn_add _ _ hx.2 hy.2)

/-- |v_i + w_i| <= 2 and |v_i − w_i| summed: Δ <= 2, for |v|₁ = |w|₁ = 1. -/
theorem two_bounds (v1 v2 w1 w2 : Q) (hv : A (absQ v1) (absQ v2) = ratR.one) (hw : A (absQ w1) (absQ w2) = ratR.one) :
    ratPos.nn (A T2 (N (absQ (A v1 w1)))) ∧ ratPos.nn (A T2 (N (absQ (A v2 w2)))) ∧
    ratPos.nn (A T2 (N (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2)))))) := by
  have e2 : T2 = A (A (absQ v1) (absQ v2)) (A (absQ w1) (absQ w2)) := by rw [hv, hw]
  have a1 := tri_add v1 w1
  have a2 := tri_add v2 w2
  have d1 := tri v1 w1
  have d2 := tri v2 w2
  have n1 := abs_nn v1
  have n2 := abs_nn v2
  have m1 := abs_nn w1
  have m2 := abs_nn w2
  rw [e2]
  refine ⟨?_, ?_, ?_⟩
  · exact nn_eq _ (A (A (A (absQ v1) (absQ w1)) (N (absQ (A v1 w1)))) (A (absQ v2) (absQ w2))) (by lib_ring)
      (ratPos.nn_add _ _ a1 (ratPos.nn_add _ _ n2 m2))
  · exact nn_eq _ (A (A (A (absQ v2) (absQ w2)) (N (absQ (A v2 w2)))) (A (absQ v1) (absQ w1))) (by lib_ring)
      (ratPos.nn_add _ _ a2 (ratPos.nn_add _ _ n1 m1))
  · exact nn_eq _ (A (A (A (absQ v1) (absQ w1)) (N (absQ (A v1 (N w1)))))
      (A (A (absQ v2) (absQ w2)) (N (absQ (A v2 (N w2)))))) (by lib_ring) (ratPos.nn_add _ _ d1 d2)

/-- **r' − r + 2Δ >= 0** (r = |v|², r' = |w|²). -/
theorem rr (v1 v2 w1 w2 : Q) (hv : A (absQ v1) (absQ v2) = ratR.one) (hw : A (absQ w1) (absQ w2) = ratR.one) :
    ratPos.nn (A (A (A (M w1 w1) (M w2 w2)) (N (A (M v1 v1) (M v2 v2))))
      (M T2 (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2)))))) := by
  have tb := two_bounds v1 v2 w1 w2 hv hw
  have p1 := (abs_mul_ge (A v1 (N w1)) (A v1 w1)).1
  have p2 := (abs_mul_ge (A v2 (N w2)) (A v2 w2)).1
  have q1 := ratPos.nn_mul _ _ (abs_nn (A v1 (N w1))) tb.1
  have q2 := ratPos.nn_mul _ _ (abs_nn (A v2 (N w2))) tb.2.1
  exact nn_eq _ (A (A (A (M (absQ (A v1 (N w1))) (absQ (A v1 w1))) (N (M (A v1 (N w1)) (A v1 w1))))
        (M (absQ (A v1 (N w1))) (A T2 (N (absQ (A v1 w1))))))
      (A (A (M (absQ (A v2 (N w2))) (absQ (A v2 w2))) (N (M (A v2 (N w2)) (A v2 w2))))
        (M (absQ (A v2 (N w2))) (A T2 (N (absQ (A v2 w2)))))))
    (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ p1 q1) (ratPos.nn_add _ _ p2 q2))

/-- **The lower/lower injectivity bound**: |q − q'|₁² <= 34 X. -/
theorem lo_inj (m m' v1 v2 w1 w2 D D' : Q) (hm' : ratPos.nn m') (hmm : ratPos.nn (A m (N m')))
    (hm1 : ratPos.nn (A ratR.one (N m)))
    (hv : A (absQ v1) (absQ v2) = ratR.one) (hw : A (absQ w1) (absQ w2) = ratR.one)
    (eD : D = A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m))
    (eD' : D' = A (A (M (M m' m') (A (M w1 w1) (M w2 w2))) ratR.one) (N m'))
    (hD : ratPos.nn (A (A D D) (N ratR.one))) (hD' : ratPos.nn (A (A D' D') (N ratR.one))) :
    ratPos.nn (A (M (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (absQ (A (M (M (M m m) D') v1) (N (M (M (M m' m') D) w1)))) (absQ (A (M (M (M m m) D') v2) (N (M (M (M m' m') D) w2))))))
      (N (M (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))) (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2)))))))) := by
  have hm : ratPos.nn m := nn_eq _ (A (A m (N m')) m') (by lib_ring) (ratPos.nn_add _ _ hmm hm')
  have hDn : ratPos.nn D := by
    have t := ratPos.nn_add _ _ hD one_nn'
    exact LoClamp.cancel_pos (A ratR.one ratR.one) D (ratPos.nn_add _ _ one_nn' one_nn') (fun h0 => by
      have e1 : (A ratR.one ratR.one).num = 2 := rfl
      have e0 : (zeroQ).num = 0 := rfl
      have h' := congrArg Q.num h0
      rw [e1, e0] at h'
      exact Int.noConfusion h' (fun h'' => Nat.noConfusion h'')) (nn_eq _ _ (by lib_ring) t)
  have hDn' : ratPos.nn D' := by
    have t := ratPos.nn_add _ _ hD' one_nn'
    exact LoClamp.cancel_pos (A ratR.one ratR.one) D' (ratPos.nn_add _ _ one_nn' one_nn') (fun h0 => by
      have e1 : (A ratR.one ratR.one).num = 2 := rfl
      have e0 : (zeroQ).num = 0 := rfl
      have h' := congrArg Q.num h0
      rw [e1, e0] at h'
      exact Int.noConfusion h' (fun h'' => Nat.noConfusion h'')) (nn_eq _ _ (by lib_ring) t)
  have hα : ratPos.nn (M (M m m) D') := ratPos.nn_mul _ _ (ratPos.nn_sq m) hDn'
  have hβ : ratPos.nn (M (M m' m') D) := ratPos.nn_mul _ _ (ratPos.nn_sq m') hDn
  have s := xs (M (M m m) D') (M (M m' m') D) v1 v2 w1 w2 hα hβ hv hw
  have sa := (abs_ge (A (M (M m m) D') (N (M (M m' m') D)))).1
  have a := xa (M (M m m) D') (M (M m' m') D) v1 v2 w1 w2 hα hβ hv hw
  have dx := xd m m' v1 v2 w1 w2 hm' hmm hv
  have r := rr v1 v2 w1 w2 hv hw
  have tb := (two_bounds v1 v2 w1 w2 hv hw).2.2
  have hΔ : ratPos.nn (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2)))) := ratPos.nn_add _ _ (abs_nn _) (abs_nn _)
  have hd : ratPos.nn (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))) := ratPos.nn_add _ _ (abs_nn _) (abs_nn _)
  have hm1' : ratPos.nn (A ratR.one (N m')) := nn_eq _ (A (A ratR.one (N m)) (A m (N m'))) (by lib_ring)
    (ratPos.nn_add _ _ hm1 hmm)
  generalize (A (absQ (A (M (M (M m m) D') v1) (N (M (M (M m' m') D) w1)))) (absQ (A (M (M (M m m) D') v2) (N (M (M (M m' m') D) w2))))) = XX at s a ⊢
  generalize absQ (A (M (M m m) D') (N (M (M m' m') D))) = S at s sa
  generalize (A (absQ (A v1 (N w1))) (absQ (A v2 (N w2)))) = Δ at a dx r tb hΔ
  generalize (A (absQ (A (M m v1) (N (M m' w1)))) (absQ (A (M m v2) (N (M m' w2))))) = d at dx hd ⊢
  subst eD eD'
  generalize A (M v1 v1) (M v2 v2) = rv at sa r hD
  generalize A (M w1 w1) (M w2 w2) = rw at sa r a hD'
  have t2 : ratPos.nn T2 := ratPos.nn_add _ _ one_nn' one_nn'
  exact nn_eq _ (A (M (A (A (A m (N m')) (M m' Δ)) (N d)) (A (A (A m (N m')) (M m' Δ)) (N d))) (A (M (M T2 d) (A (A (A m (N m')) (M m' Δ)) (N d))) (A (M (A (A m (N m')) (N (M m' Δ))) (A (A m (N m')) (N (M m' Δ)))) (A (M T2 (A XX (N S))) (A (M T2 (A S (N (A (M (M m m) (A (A (M (M m' m') rw) ratR.one) (N m'))) (N (M (M m' m') (A (A (M (M m m) rv) ratR.one) (N m)))))))) (A (M T2 (M (M (M m m) (M m' m')) (A (A rw (N rv)) (M T2 Δ)))) (A (M T2 (M (M T2 (M (M m m) Δ)) (M (A ratR.one (N m')) (A ratR.one m')))) (A (M (M T2 (A T2 T2)) (A (M T2 (A (A XX XX) (N (M (M (M m m) (A (A (M (M m' m') rw) ratR.one) (N m'))) Δ)))) (M Δ (M (M m m) (A (A (A (A (M (M m' m') rw) ratR.one) (N m')) (A (A (M (M m' m') rw) ratR.one) (N m'))) (N ratR.one)))))) (A (M T2 (M (M (A m (N m')) m') (A ratR.one (A ratR.one (N m))))) (A (M T2 (M (M (M m' m') Δ) (A T2 (N Δ)))) (M (A T2 T2) (M Δ (M (A m (N m')) (A m m'))))))))))))))
    (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ t2 hd) dx) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ t2 s) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ t2 sa) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq m) (ratPos.nn_sq m')) r)) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ (ratPos.nn_sq m) hΔ)) (ratPos.nn_mul _ _ hm1' (ratPos.nn_add _ _ one_nn' hm')))) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ t2 (ratPos.nn_add _ _ t2 t2)) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ t2 a) (ratPos.nn_mul _ _ hΔ (ratPos.nn_mul _ _ (ratPos.nn_sq m) hD')))) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hmm hm') (ratPos.nn_add _ _ one_nn' hm1))) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq m') hΔ) tb)) (ratPos.nn_mul _ _ (ratPos.nn_add _ _ t2 t2) (ratPos.nn_mul _ _ hΔ (ratPos.nn_mul _ _ hmm (ratPos.nn_add _ _ hm hm'))))))))))))))

end LoInj
#print axioms LoInj.one_nn'
#print axioms LoInj.xs
#print axioms LoInj.xa
#print axioms LoInj.ub2
#print axioms LoInj.xd
#print axioms LoInj.tri_add
#print axioms LoInj.two_bounds
#print axioms LoInj.rr
#print axioms LoInj.lo_inj
