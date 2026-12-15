/-
  hodge/PhiInj.lean — HODGE goal HC-T1c-f2c (ii) (lower/lower injectivity, the quadratic chart at the south pole):
  for phi(q) = |q|₁ q on Gaussian rationals q = (a₁, a₂), q' = (b₁, b₂), with
    m = |a₁| + |a₂|, m' = |b₁| + |b₂|, d = |a₁ − b₁| + |a₂ − b₂|, F = |m a₁ − m' b₁| + |m a₂ − m' b₂|,
  one has d² ≤ 3 F. Proof without division: with s = |m − m'| and S = m + m',
    F ≥ s S (reverse triangle), 2F ≥ S (d − s) (splitting m q − m' q' two ways), s ≤ d ≤ S,
  and 3F − d² = (F − sS) + s(S − d) + (2F − S(d − s)) + (S − d)(d − s).
    rt        |m x − m' y| ≥ ±(m|x| − m'|y|)
    rt2       |m x − m' y| ≥ m|x − y| − |m − m'||y| and ≥ m'|x − y| − |m − m'||x|
    rt1, tri  |x − y| ≥ ±(|x| − |y|), |x − y| ≤ |x| + |y|
    phi_inj   the statement
  Lean 4 core plus hodge/LoClamp. Proofs by hand.
-/
import hodge.LoClamp

namespace PhiInj
open LibRat Open.RQ QAbs LoClamp LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

theorem rt (m m' x y : Q) (hm : ratPos.nn m) (hm' : ratPos.nn m') :
    ratPos.nn (A (absQ (A (M m x) (N (M m' y)))) (N (A (M m (absQ x)) (N (M m' (absQ y)))))) ∧
    ratPos.nn (A (absQ (A (M m x) (N (M m' y)))) (N (A (M m' (absQ y)) (N (M m (absQ x)))))) := by
  have hz := abs_ge (A (M m x) (N (M m' y)))
  constructor
  · have hy := abs_ge y
    cases abs_cases x with
    | inl h =>
      rw [h.1]
      refine nn_eq _ (A (A (absQ (A (M m x) (N (M m' y)))) (N (A (M m x) (N (M m' y))))) (M m' (A (absQ y) (N y))))
        (by lib_ring) ?_
      exact ratPos.nn_add _ _ hz.1 (ratPos.nn_mul _ _ hm' hy.1)
    | inr h =>
      rw [h.1]
      refine nn_eq _ (A (A (absQ (A (M m x) (N (M m' y)))) (A (M m x) (N (M m' y)))) (M m' (A (absQ y) y)))
        (by lib_ring) ?_
      exact ratPos.nn_add _ _ hz.2 (ratPos.nn_mul _ _ hm' hy.2)
  · have hx := abs_ge x
    cases abs_cases y with
    | inl h =>
      rw [h.1]
      refine nn_eq _ (A (A (absQ (A (M m x) (N (M m' y)))) (A (M m x) (N (M m' y)))) (M m (A (absQ x) (N x))))
        (by lib_ring) ?_
      exact ratPos.nn_add _ _ hz.2 (ratPos.nn_mul _ _ hm hx.1)
    | inr h =>
      rw [h.1]
      refine nn_eq _ (A (A (absQ (A (M m x) (N (M m' y)))) (N (A (M m x) (N (M m' y))))) (M m (A (absQ x) x)))
        (by lib_ring) ?_
      exact ratPos.nn_add _ _ hz.1 (ratPos.nn_mul _ _ hm hx.2)

/-- |m a + c b| ≥ m |a| − |c||b| for m ≥ 0. -/
theorem rt_gen (m c a b : Q) (_hm : ratPos.nn m) :
    ratPos.nn (A (absQ (A (M m a) (M c b))) (N (A (M m (absQ a)) (N (M (absQ c) (absQ b)))))) := by
  have hz := abs_ge (A (M m a) (M c b))
  have hc := abs_mul_ge c b
  cases abs_cases a with
  | inl h =>
    rw [h.1]
    refine nn_eq _ (A (A (absQ (A (M m a) (M c b))) (N (A (M m a) (M c b)))) (A (M (absQ c) (absQ b)) (M c b)))
      (by lib_ring) ?_
    exact ratPos.nn_add _ _ hz.1 hc.2
  | inr h =>
    rw [h.1]
    refine nn_eq _ (A (A (absQ (A (M m a) (M c b))) (A (M m a) (M c b))) (A (M (absQ c) (absQ b)) (N (M c b))))
      (by lib_ring) ?_
    exact ratPos.nn_add _ _ hz.2 hc.1

theorem rt2 (m m' x y : Q) (hm : ratPos.nn m) (hm' : ratPos.nn m') :
    ratPos.nn (A (absQ (A (M m x) (N (M m' y))))
      (N (A (M m (absQ (A x (N y)))) (N (M (absQ (A m (N m'))) (absQ y)))))) ∧
    ratPos.nn (A (absQ (A (M m x) (N (M m' y))))
      (N (A (M m' (absQ (A x (N y)))) (N (M (absQ (A m (N m'))) (absQ x)))))) := by
  constructor
  · have e : A (M m x) (N (M m' y)) = A (M m (A x (N y))) (M (A m (N m')) y) := by lib_ring
    rw [e]
    exact rt_gen m (A m (N m')) (A x (N y)) y hm
  · have e : A (M m x) (N (M m' y)) = A (M m' (A x (N y))) (M (A m (N m')) x) := by lib_ring
    rw [e]
    exact rt_gen m' (A m (N m')) (A x (N y)) x hm'

theorem rt1 (x y : Q) :
    ratPos.nn (A (absQ (A x (N y))) (N (A (absQ x) (N (absQ y))))) ∧
    ratPos.nn (A (absQ (A x (N y))) (N (A (absQ y) (N (absQ x))))) := by
  have h := rt ratR.one ratR.one x y ⟨1, rfl⟩ ⟨1, rfl⟩
  have e : A (M ratR.one x) (N (M ratR.one y)) = A x (N y) := by lib_ring
  rw [e] at h
  constructor
  · exact nn_eq _ _ (by lib_ring) h.1
  · exact nn_eq _ _ (by lib_ring) h.2

theorem tri (x y : Q) : ratPos.nn (A (A (absQ x) (absQ y)) (N (absQ (A x (N y))))) := by
  have hx := abs_ge x
  have hy := abs_ge y
  cases abs_cases (A x (N y)) with
  | inl h =>
    rw [h.1]
    exact nn_eq _ (A (A (absQ x) (N x)) (A (absQ y) y)) (by lib_ring) (ratPos.nn_add _ _ hx.1 hy.2)
  | inr h =>
    rw [h.1]
    exact nn_eq _ (A (A (absQ x) x) (A (absQ y) (N y))) (by lib_ring) (ratPos.nn_add _ _ hx.2 hy.1)

/-- **Injectivity of phi(q) = |q|₁ q with a square modulus**: d² ≤ 3 F. -/
theorem phi_inj (a1 a2 b1 b2 : Q) :
    ratPos.nn (A (M (A (A ratR.one ratR.one) ratR.one)
        (A (absQ (A (M (A (absQ a1) (absQ a2)) a1) (N (M (A (absQ b1) (absQ b2)) b1))))
           (absQ (A (M (A (absQ a1) (absQ a2)) a2) (N (M (A (absQ b1) (absQ b2)) b2))))))
      (N (M (A (absQ (A a1 (N b1))) (absQ (A a2 (N b2)))) (A (absQ (A a1 (N b1))) (absQ (A a2 (N b2))))))) := by
  have hm : ratPos.nn (A (absQ a1) (absQ a2)) := ratPos.nn_add _ _ (abs_nn a1) (abs_nn a2)
  have hm' : ratPos.nn (A (absQ b1) (absQ b2)) := ratPos.nn_add _ _ (abs_nn b1) (abs_nn b2)
  generalize em : A (absQ a1) (absQ a2) = m at hm ⊢
  generalize em' : A (absQ b1) (absQ b2) = m' at hm' ⊢
  have r1 := rt m m' a1 b1 hm hm'
  have r2 := rt m m' a2 b2 hm hm'
  have u1 := rt2 m m' a1 b1 hm hm'
  have u2 := rt2 m m' a2 b2 hm hm'
  have t1 := rt1 a1 b1
  have t2 := rt1 a2 b2
  have w1 := tri a1 b1
  have w2 := tri a2 b2
  generalize ef1 : absQ (A (M m a1) (N (M m' b1))) = F1 at r1 u1 ⊢
  generalize ef2 : absQ (A (M m a2) (N (M m' b2))) = F2 at r2 u2 ⊢
  generalize ed1 : absQ (A a1 (N b1)) = d1 at u1 t1 w1 ⊢
  generalize ed2 : absQ (A a2 (N b2)) = d2 at u2 t2 w2 ⊢
  have hs := abs_nn (A m (N m'))
  -- s ≤ d and the bound F ≥ s S
  have sd : ratPos.nn (A (A d1 d2) (N (absQ (A m (N m'))))) ∧
      ratPos.nn (A (A F1 F2) (N (M (absQ (A m (N m'))) (A m m')))) := by
    cases abs_cases (A m (N m')) with
    | inl h =>
      rw [h.1]
      constructor
      · rw [← em, ← em']
        exact nn_eq _ (A (A d1 (N (A (absQ a1) (N (absQ b1))))) (A d2 (N (A (absQ a2) (N (absQ b2))))))
          (by lib_ring) (ratPos.nn_add _ _ t1.1 t2.1)
      · refine nn_eq _ (A (A F1 (N (A (M m (absQ a1)) (N (M m' (absQ b1))))))
            (A F2 (N (A (M m (absQ a2)) (N (M m' (absQ b2))))))) ?_ (ratPos.nn_add _ _ r1.1 r2.1)
        rw [← em, ← em']
        lib_ring
    | inr h =>
      rw [h.1]
      constructor
      · rw [← em, ← em']
        exact nn_eq _ (A (A d1 (N (A (absQ b1) (N (absQ a1))))) (A d2 (N (A (absQ b2) (N (absQ a2))))))
          (by lib_ring) (ratPos.nn_add _ _ t1.2 t2.2)
      · refine nn_eq _ (A (A F1 (N (A (M m' (absQ b1)) (N (M m (absQ a1))))))
            (A F2 (N (A (M m' (absQ b2)) (N (M m (absQ a2))))))) ?_ (ratPos.nn_add _ _ r1.2 r2.2)
        rw [← em, ← em']
        lib_ring
  generalize es : absQ (A m (N m')) = s at sd u1 u2 hs
  -- 2F ≥ S (d − s)
  have two : ratPos.nn (A (A (A F1 F2) (A F1 F2)) (N (M (A m m') (A (A d1 d2) (N s))))) := by
    refine nn_eq _ (A (A (A F1 (N (A (M m d1) (N (M s (absQ b1)))))) (A F2 (N (A (M m d2) (N (M s (absQ b2)))))))
        (A (A F1 (N (A (M m' d1) (N (M s (absQ a1)))))) (A F2 (N (A (M m' d2) (N (M s (absQ a2))))))))
      ?_ (ratPos.nn_add _ _ (ratPos.nn_add _ _ u1.1 u2.1) (ratPos.nn_add _ _ u1.2 u2.2))
    rw [← em, ← em']
    lib_ring
  -- d ≤ S
  have dS : ratPos.nn (A (A m m') (N (A d1 d2))) := by
    rw [← em, ← em']
    exact nn_eq _ (A (A (A (absQ a1) (absQ b1)) (N d1)) (A (A (absQ a2) (absQ b2)) (N d2))) (by lib_ring)
      (ratPos.nn_add _ _ w1 w2)
  have p1 := ratPos.nn_mul _ _ hs dS
  have p2 := ratPos.nn_mul _ _ dS sd.1
  exact nn_eq _ (A (A (A (A F1 F2) (N (M s (A m m')))) (M s (A (A m m') (N (A d1 d2)))))
      (A (A (A (A F1 F2) (A F1 F2)) (N (M (A m m') (A (A d1 d2) (N s)))))
        (M (A (A m m') (N (A d1 d2))) (A (A d1 d2) (N s)))))
    (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ sd.2 p1) (ratPos.nn_add _ _ two p2))

end PhiInj

#print axioms PhiInj.nn_eq
#print axioms PhiInj.rt
#print axioms PhiInj.rt_gen
#print axioms PhiInj.rt2
#print axioms PhiInj.rt1
#print axioms PhiInj.tri
#print axioms PhiInj.phi_inj
