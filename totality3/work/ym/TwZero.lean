/-
  ym/TwZero — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 11): the mode (0,0,0) of a box with phases.
  Its determinant round a chain of n = 2^k sites is dt m n + t, where m is the sum of the lowest masses of the other directions and
  t = 2 − 2 cos θ.  Both terms are compared with n² times a mass.
    up_st    if (4 − y) d ≤ 4 y with 0 ≤ y ≤ 1, d ≥ 0, then (4 − 4y) d (d + 4) ≤ 4 (4y)
    up       **n² m ≤ dt m n, and (4 − n² m) dt m n ≤ 4 n² m, for n = 2^k, m ≥ 0, n² m ≤ 4**; so dt m n ≤ 2 n² m if n² m ≤ 2
    dn_st    the step for t: 12 y − y² ≤ 12 t gives the same for 4y and t (4 − t), for 0 ≤ y ≤ 12 and t ≤ 2
    down     **for t_{k+1} = t_k (4 − t_k), t_0 = s, y = 4^k s: t ≤ y and 12 y − y² ≤ 12 t**, as long as t_j ≤ 2 before the last step
    zero     **so with y = n² s ≤ 10 the factor of the mode (0,0,0) is between (n² (m + s))/6 and 2 n² (m + s)**, n² m ≤ 2
  With n² s = (2 n sin (θ/2n))² ≤ π² the last bound covers all phases θ ≤ π.  So the factor is, up to constants, the sum of the squares of the phases
  in lattice units, whichever direction is read as the chain, when the sides are comparable.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwBox

namespace TwZero

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- four times -/
def f4 (y : R) : R := K.mul (fo K) y

/-- 4^k m -/
def yy (m : R) : Nat → R
  | 0 => m
  | k + 1 => f4 K (yy m k)

theorem yy_nn (h1 : O.le K.zero K.one) (m : R) (hm : O.le K.zero m) : ∀ k, O.le K.zero (yy K m k)
  | 0 => hm
  | k + 1 => O.mul_nonneg _ _ (nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)) (yy_nn h1 m hm k)

theorem yy_sq (m : R) : ∀ k, yy K m k = K.mul (K.mul (cN K (2 ^ k)) (cN K (2 ^ k))) m
  | 0 => by
    show m = K.mul (K.mul (K.add K.one K.zero) (K.add K.one K.zero)) m
    lib_ring
  | k + 1 => by
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      show 2 ^ k * 2 = _
      lib_nat
    show K.mul (fo K) (yy K m k) = _
    rw [yy_sq m k, e, SU2Char.cN_add]
    generalize cN K (2 ^ k) = x
    unfold fo tw
    lib_ring

/-- the algebra of the step from above, f for 4 -/
theorem up_al (f y d : R) : K.add (K.mul (K.mul (K.add f (K.neg y)) (K.add f (K.neg y))) (K.mul f (K.mul f y)))
    (K.neg (K.mul (K.mul (K.add f (K.neg y)) (K.add f (K.neg y))) (K.mul (K.add f (K.neg (K.mul f y))) (K.mul d (K.add d f))))) =
    K.add (K.mul (K.mul f (K.add K.one (K.neg y))) (K.add (K.mul (K.add (K.mul f y) (K.neg (K.mul (K.add f (K.neg y)) d))) (K.add (K.mul (K.add f (K.neg y)) d) (K.mul f (K.add f (K.neg y)))))
      (K.mul (K.mul f y) (K.add (K.mul f y) (K.neg (K.mul (K.add f (K.neg y)) d))))))
      (K.mul (K.mul (K.mul f f) y) (K.add (K.mul (K.mul f (K.add f (K.neg (K.add K.one K.one)))) y) (K.mul y y))) := by lib_ring

/-- **the step from above** -/
theorem up_st (h1 : O.le K.zero K.one) (y d : R) (y0 : O.le K.zero y) (y1 : O.le y K.one) (d0 : O.le K.zero d)
    (h : O.le (K.mul (K.add (fo K) (K.neg y)) d) (f4 K y)) : O.le (K.mul (K.add (fo K) (K.neg (f4 K y))) (K.mul d (K.add d (fo K)))) (f4 K (f4 K y)) := by
  have v := to_sub K O _ _ y1
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have f2 : O.le K.zero (K.add (fo K) (K.neg (K.add K.one K.one))) := of_cert K O _ _ _ t0 (by
    unfold fo tw
    lib_ring)
  have u1 : O.le K.one (K.add (fo K) (K.neg y)) := of_cert K O _ _ _ (nn_add K O _ _ v t0) (by
    unfold fo tw
    lib_ring)
  have u0 := O.le_trans _ _ _ h1 u1
  have e := to_sub K O _ _ h
  have ud := O.mul_nonneg _ _ u0 d0
  have b := nn_add K O _ _ (O.mul_nonneg _ _ e (nn_add K O _ _ ud (O.mul_nonneg _ _ f0 u0))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 y0) e)
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 v) b
  have s := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 f0) y0) (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 f2) y0) (O.mul_nonneg _ _ y0 y0))
  refine TwistDet.can K O (K.mul (K.add (fo K) (K.neg y)) (K.add (fo K) (K.neg y))) _ _ ?_ (of_cert K O _ _ _ (nn_add K O _ _ c s) (up_al K (fo K) y d))
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.one_mul K.one).symm) (TwGroup.mul2 K O _ _ _ _ h1 h1 u1 u1)

theorem dt_pw (m : R) (k : Nat) : dt K m (2 ^ (k + 1)) = K.mul (dt K m (2 ^ k)) (K.add (dt K m (2 ^ k)) (fo K)) := by
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    show 2 ^ k * 2 = _
    lib_nat
  rw [e, dt_dbl]

theorem dt_1 (m : R) : dt K m (2 ^ 0) = m := by
  show K.add (K.add (tw K) m) (K.neg (tw K)) = m
  lib_ring

/-- 4 y ≤ 4 gives y ≤ 1 -/
theorem quart (h1 : O.le K.zero K.one) (y : R) (h : O.le (f4 K y) (fo K)) : O.le y K.one := by
  refine TwistDet.can K O (fo K) _ _ (of_cert K O _ _ _ (nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)) (by
    unfold fo tw
    lib_ring)) (O.le_trans _ _ _ h (R2aAbs.leq K O _ _ (by lib_ring)))

/-- **dt from both sides** -/
theorem up (h1 : O.le K.zero K.one) (m : R) (hm : O.le K.zero m) : ∀ k, O.le (yy K m k) (fo K) →
    O.le (yy K m k) (dt K m (2 ^ k)) ∧ O.le (K.mul (K.add (fo K) (K.neg (yy K m k))) (dt K m (2 ^ k))) (f4 K (yy K m k))
  | 0, _ => by
    rw [dt_1]
    refine ⟨O.le_refl _, of_cert K O _ _ _ (O.mul_nonneg _ _ hm hm) ?_⟩
    show K.add (K.mul (fo K) m) (K.neg (K.mul (K.add (fo K) (K.neg m)) m)) = K.mul m m
    generalize fo K = w
    lib_ring
  | k + 1, h => by
    have y0 := yy_nn K O h1 m hm k
    have y1 := quart K O h1 _ h
    have f1 : O.le K.one (fo K) := of_cert K O _ _ _ (nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)) (by
      unfold fo tw
      lib_ring)
    obtain ⟨_, b⟩ := up h1 m hm k (O.le_trans _ _ _ y1 f1)
    refine ⟨?_, ?_⟩
    · rw [yy_sq]
      exact dt_low K O h1 m hm (2 ^ (k + 1))
    · rw [dt_pw]
      exact up_st K O h1 _ _ y0 y1 (dt_nn K O h1 m hm (2 ^ k)) b

/-- 12 = 4 · 4 − 4 -/
theorem tv : cN K 12 = K.add (K.mul (fo K) (fo K)) (K.neg (fo K)) := by
  have e : cN K 12 = K.add (fo K) (K.add (fo K) (fo K)) := by
    show K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))))))))) = _
    unfold fo tw
    lib_ring
  have g : fo K = K.add K.one (K.add K.one (K.add K.one K.one)) := by
    unfold fo tw
    lib_ring
  have m : K.mul (fo K) (fo K) = K.add (fo K) (K.add (fo K) (K.add (fo K) (fo K))) := by
    have k : ∀ x : R, K.mul x (K.add K.one (K.add K.one (K.add K.one K.one))) = K.add x (K.add x (K.add x x)) := fun x => by lib_ring
    have k' := k (fo K)
    rw [← g] at k'
    exact k'
  rw [e, m]
  generalize fo K = x
  lib_ring

/-- the algebra of the step from below, f for 4 -/
theorem dn_al (f c y t : R) (hc : c = K.add (K.mul f f) (K.neg f)) : K.add (K.mul c (K.mul c (K.mul t (K.add f (K.neg t))))) (K.neg (K.mul c (K.add (K.mul c (K.mul f y)) (K.neg (K.mul (K.mul f y) (K.mul f y)))))) =
    K.add (K.mul (K.add (K.mul c t) (K.neg (K.add (K.mul c y) (K.neg (K.mul y y))))) (K.add (K.mul c (K.add f (K.neg (K.add t t)))) (K.add (K.mul c t) (K.neg (K.add (K.mul c y) (K.neg (K.mul y y)))))))
      (K.mul (K.mul (K.mul y y) y) (K.add c (K.add c (K.neg y)))) := by
  rw [hc]
  lib_ring

/-- **the step from below** -/
theorem dn_st (h1 : O.le K.zero K.one) (y t : R) (y0 : O.le K.zero y) (y1 : O.le y (cN K 12)) (t2 : O.le t (tw K))
    (h : O.le (K.add (K.mul (cN K 12) y) (K.neg (K.mul y y))) (K.mul (cN K 12) t)) :
    O.le (K.add (K.mul (cN K 12) (f4 K y)) (K.neg (K.mul (f4 K y) (f4 K y)))) (K.mul (cN K 12) (K.mul t (K.add (fo K) (K.neg t)))) := by
  have e := to_sub K O _ _ h
  have c12 := SU2CharExp.cN_nn K O h1 12
  have t2' := to_sub K O _ _ t2
  have q : O.le K.zero (K.add (fo K) (K.neg (K.add t t))) := of_cert K O _ _ _ (nn_add K O _ _ t2' t2') (by
    unfold fo
    generalize tw K = w
    lib_ring)
  have w := O.mul_nonneg _ _ e (nn_add K O _ _ (O.mul_nonneg _ _ c12 q) e)
  have z := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ y0 y0) y0) (nn_add K O _ _ c12 (to_sub K O _ _ y1))
  exact TwistDet.can K O (cN K 12) _ _ (TwSplit.one_le K O h1 12 (Nat.succ_pos 11)) (of_cert K O _ _ _ (nn_add K O _ _ w z) (dn_al K (fo K) (cN K 12) y t (tv K)))

section
variable (s : R) (t : Nat → R) (e0 : t 0 = s) (es : ∀ k, t (k + 1) = K.mul (t k) (K.add (fo K) (K.neg (t k))))

include e0 es in
/-- **t from both sides** -/
theorem down (h1 : O.le K.zero K.one) (hs : O.le K.zero s) : ∀ k, (∀ j, j < k → O.le K.zero (t j) ∧ O.le (t j) (tw K)) → (∀ j, j < k → O.le (yy K s j) (cN K 12)) →
    O.le (t k) (yy K s k) ∧ O.le (K.add (K.mul (cN K 12) (yy K s k)) (K.neg (K.mul (yy K s k) (yy K s k)))) (K.mul (cN K 12) (t k))
  | 0, _, _ => by
    rw [e0]
    refine ⟨O.le_refl _, of_cert K O _ _ _ (O.mul_nonneg _ _ hs hs) ?_⟩
    show K.add (K.mul (cN K 12) s) (K.neg (K.add (K.mul (cN K 12) s) (K.neg (K.mul s s)))) = K.mul s s
    generalize cN K 12 = w
    lib_ring
  | k + 1, h, hy => by
    obtain ⟨a, b⟩ := down h1 hs k (fun j hj => h j (Nat.lt_succ_of_lt hj)) (fun j hj => hy j (Nat.lt_succ_of_lt hj))
    obtain ⟨_, t2⟩ := h k (Nat.lt_succ_self k)
    have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
    rw [es k]
    refine ⟨of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ f0 (to_sub K O _ _ a)) (TwistGap.sq0 K O (t k))) ?_,
      dn_st K O h1 _ _ (yy_nn K O h1 s hs k) (hy k (Nat.lt_succ_self k)) t2 b⟩
    show K.add (K.mul (fo K) (yy K s k)) (K.neg (K.mul (t k) (K.add (fo K) (K.neg (t k))))) = _
    generalize fo K = w
    generalize yy K s k = y
    generalize t k = x
    lib_ring
end

/-- **the factor of the mode (0,0,0)**: x = n² m, y = n² s, d = dt m n -/
theorem zero (h1 : O.le K.zero K.one) (x d y t : R) (x0 : O.le K.zero x) (x2 : O.le x (tw K)) (y0 : O.le K.zero y) (y2 : O.le y (cN K 10))
    (a : O.le x d) (b : O.le (K.mul (K.add (fo K) (K.neg x)) d) (f4 K x)) (c : O.le t y)
    (e : O.le (K.add (K.mul (cN K 12) y) (K.neg (K.mul y y))) (K.mul (cN K 12) t)) :
    O.le (K.mul (tw K) (K.add x y)) (K.mul (cN K 12) (K.add d t)) ∧ O.le (K.add d t) (K.mul (tw K) (K.add x y)) := by
  have d0 := O.le_trans _ _ _ x0 a
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  constructor
  · refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 12) (to_sub K O _ _ a)) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 10) x0))
      (nn_add K O _ _ (to_sub K O _ _ e) (O.mul_nonneg _ _ y0 (to_sub K O _ _ y2)))) ?_
    have e12 : cN K 12 = K.add (tw K) (cN K 10) := by
      show K.add K.one (K.add K.one (cN K 10)) = _
      unfold tw
      lib_ring
    rw [e12]
    generalize cN K 10 = w
    generalize tw K = v
    lib_ring
  · -- 2 d ≤ 4 x
    have u : O.le d (K.mul (tw K) x) := TwistDet.can K O (tw K) _ _ (of_cert K O _ _ _ h1 (by
      unfold tw
      lib_ring)) (of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ b) (O.mul_nonneg _ _ (to_sub K O _ _ x2) d0)) (by
      unfold f4 fo tw
      lib_ring))
    exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ u) (nn_add K O _ _ (to_sub K O _ _ c) y0)) (by
      unfold tw
      lib_ring)

end TwZero
#print axioms TwZero.yy_nn
#print axioms TwZero.yy_sq
#print axioms TwZero.up_st
#print axioms TwZero.dt_pw
#print axioms TwZero.dt_1
#print axioms TwZero.quart
#print axioms TwZero.up
#print axioms TwZero.dn_st
#print axioms TwZero.down
#print axioms TwZero.zero
#print axioms TwZero.up_al
#print axioms TwZero.tv
#print axioms TwZero.dn_al
