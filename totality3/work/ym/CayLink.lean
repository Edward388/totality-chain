/-
  ym/CayLink — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 5): one link in the coordinates of Cayley.
  A vector v gives the unit quaternion u(v) = (1 − |v|², 2 v) / (1 + |v|²); i stands for the inverse of 1 + |v|².
    cy_un     u(v) is a unit quaternion
    cy_df     1 − re u(v) = 2 |v|² i
    cy_two    **1 − re (u(v) u(v')*) = 2 |v − v'|² i i'**, exactly: the defect of a temporal plaquette is the square of the distance, up to the
              factors of the two points
    cy_up, cy_lo   2 |v − v'|² ≤ (1 + r)² (1 − re (u u'*)) and 1 − re (u u'*) ≤ 2 |v − v'|² for |v|², |v'|² ≤ r
    cy_on     every unit quaternion with 1 + re q invertible is u(v), v = Im q / (1 + re q)
  So on the small fields |v|² ≤ r the time part of the action is a quadratic form up to the factor (1 + r)².  The space plaquettes and the
  density of the coordinates are not treated here.
  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.StepCost

namespace CayLink

open YMChain QBinom UVRec TwistGap
open StepCost (S)

variable {R : Type} (K : DetChain.CRing R)

/-- 1 + |v|² -/
def sv (v : V3 R) : R := K.add K.one (nr K v)
/-- the difference of two vectors -/
def df (a b : V3 R) : V3 R := ⟨K.add a.x (K.neg b.x), K.add a.y (K.neg b.y), K.add a.z (K.neg b.z)⟩
/-- the point with the coordinates v, i the inverse of 1 + |v|² -/
def cy (v : V3 R) (i : R) : H4 R :=
  ⟨K.mul i (K.add K.one (K.neg (nr K v))), ⟨K.mul (K.add i i) v.x, K.mul (K.add i i) v.y, K.mul (K.add i i) v.z⟩⟩

theorem nr_e (v : V3 R) : nr K v = K.add (K.add (K.mul v.x v.x) (K.mul v.y v.y)) (K.mul v.z v.z) := by
  unfold nr dot
  lib_ring

theorem S_e (a b : H4 R) : S K a b = K.add (K.mul a.w b.w) (K.add (K.add (K.mul a.v.x b.v.x) (K.mul a.v.y b.v.y)) (K.mul a.v.z b.v.z)) := by
  unfold StepCost.S qm qc dot ng
  dsimp only
  lib_ring

theorem cy_un (v : V3 R) (i : R) (h : K.mul (sv K v) i = K.one) : qn K (cy K v i) = K.one := by
  have e : K.one = K.mul (K.mul (sv K v) i) (K.mul (sv K v) i) := by rw [h, K.one_mul]
  refine Eq.trans ?_ e.symm
  unfold qn cy sv
  rw [nr_e, nr_e]
  show K.add (K.mul (K.mul i _) (K.mul i _)) (K.add (K.add (K.mul (K.mul (K.add i i) v.x) (K.mul (K.add i i) v.x)) (K.mul (K.mul (K.add i i) v.y) (K.mul (K.add i i) v.y))) (K.mul (K.mul (K.add i i) v.z) (K.mul (K.add i i) v.z))) = _
  lib_ring

theorem cy_df (v : V3 R) (i : R) (h : K.mul (sv K v) i = K.one) : K.add K.one (K.neg (cy K v i).w) = K.mul (K.add i i) (nr K v) := by
  refine (congrArg (fun t => K.add t (K.neg (cy K v i).w)) h.symm).trans ?_
  show K.add (K.mul (K.add K.one (nr K v)) i) (K.neg (K.mul i (K.add K.one (K.neg (nr K v))))) = _
  generalize nr K v = n
  lib_ring

/-- **the defect of two points** -/
theorem cy_two (v v' : V3 R) (i i' : R) (h : K.mul (sv K v) i = K.one) (h' : K.mul (sv K v') i' = K.one) :
    K.add K.one (K.neg (S K (cy K v i) (cy K v' i'))) = K.mul (K.mul i i') (K.add (nr K (df K v v')) (nr K (df K v v'))) := by
  have e : K.one = K.mul (K.mul (sv K v) i) (K.mul (sv K v') i') := by rw [h, h', K.one_mul]
  refine (congrArg (fun t => K.add t (K.neg (S K (cy K v i) (cy K v' i')))) e).trans ?_
  rw [S_e]
  unfold cy sv df
  rw [nr_e, nr_e, nr_e]
  dsimp only
  lib_ring

/-- **every unit quaternion away from − 1** -/
theorem cy_on (q : H4 R) (u : qn K q = K.one) (j h : R) (hj : K.mul j (K.add K.one q.w) = K.one) (hh : K.add h h = K.one) :
    cy K ⟨K.mul j q.v.x, K.mul j q.v.y, K.mul j q.v.z⟩ (K.mul h (K.add K.one q.w)) = q := by
  obtain ⟨w, ⟨x, y, z⟩⟩ := q
  have m : nr K (⟨x, y, z⟩ : V3 R) = K.add K.one (K.neg (K.mul w w)) := by
    have u1 : K.add (K.mul w w) (nr K (⟨x, y, z⟩ : V3 R)) = K.one := u
    rw [← u1]
    generalize nr K (⟨x, y, z⟩ : V3 R) = n
    lib_ring
  have hj' : K.mul j (K.add K.one w) = K.one := hj
  have n1 : nr K (⟨K.mul j x, K.mul j y, K.mul j z⟩ : V3 R) = K.mul (K.mul j j) (K.add K.one (K.neg (K.mul w w))) := by
    rw [← m, nr_e, nr_e]
    show K.add (K.add (K.mul (K.mul j x) (K.mul j x)) (K.mul (K.mul j y) (K.mul j y))) (K.mul (K.mul j z) (K.mul j z)) = K.mul (K.mul j j) (K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z))
    lib_ring
  have e1 : K.mul (K.mul h (K.add K.one w)) (K.add K.one (K.neg (nr K (⟨K.mul j x, K.mul j y, K.mul j z⟩ : V3 R)))) = w := by
    rw [n1]
    have a : K.mul (K.mul h (K.add K.one w)) (K.add K.one (K.neg (K.mul (K.mul j j) (K.add K.one (K.neg (K.mul w w)))))) =
        K.add (K.mul h (K.add K.one w)) (K.neg (K.mul h (K.mul (K.mul (K.mul j (K.add K.one w)) (K.mul j (K.add K.one w))) (K.add K.one (K.neg w))))) := by lib_ring
    rw [a, hj', K.one_mul, K.one_mul]
    have b : K.add (K.mul h (K.add K.one w)) (K.neg (K.mul h (K.add K.one (K.neg w)))) = K.mul (K.add h h) w := by lib_ring
    rw [b, hh, K.one_mul]
  have e2 : ∀ t, K.mul (K.add (K.mul h (K.add K.one w)) (K.mul h (K.add K.one w))) (K.mul j t) = t := fun t => by
    have a : K.mul (K.add (K.mul h (K.add K.one w)) (K.mul h (K.add K.one w))) (K.mul j t) = K.mul (K.mul (K.add h h) (K.mul j (K.add K.one w))) t := by lib_ring
    rw [a, hh, hj', K.one_mul, K.one_mul]
  show (⟨K.mul (K.mul h (K.add K.one w)) (K.add K.one (K.neg (nr K (⟨K.mul j x, K.mul j y, K.mul j z⟩ : V3 R)))),
    ⟨K.mul (K.add (K.mul h (K.add K.one w)) (K.mul h (K.add K.one w))) (K.mul j x), K.mul (K.add (K.mul h (K.add K.one w)) (K.mul h (K.add K.one w))) (K.mul j y),
      K.mul (K.add (K.mul h (K.add K.one w)) (K.mul h (K.add K.one w))) (K.mul j z)⟩⟩ : H4 R) = _
  rw [e1, e2, e2, e2]

/-! ## the bounds -/

variable (O : ORing K)

theorem nr_nn (v : V3 R) : O.le K.zero (nr K v) := by
  rw [nr_e]
  exact nn_add K O _ _ (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _)) (TwistGap.sq0 K O _)

/-- the inverse is at most 1 -/
theorem i_le (v : V3 R) (i : R) (i0 : O.le K.zero i) (h : K.mul (sv K v) i = K.one) : O.le i K.one := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (nr_nn K O v) i0) ?_
  rw [← h]
  unfold sv
  generalize nr K v = n
  lib_ring

/-- and at least 1/(1 + r) -/
theorem i_ge (v : V3 R) (i r : R) (i0 : O.le K.zero i) (h : K.mul (sv K v) i = K.one) (hr : O.le (nr K v) r) : O.le K.one (K.mul (K.add K.one r) i) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ hr) i0) ?_
  refine (congrArg (fun t => K.add (K.mul (K.add K.one r) i) (K.neg t)) h.symm).trans ?_
  unfold sv
  generalize nr K v = n
  lib_ring

theorem mul_le1 (a b : R) (b0 : O.le K.zero b) (a1 : O.le a K.one) (b1 : O.le b K.one) : O.le (K.mul a b) K.one :=
  of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ b1) (O.mul_nonneg _ _ (to_sub K O _ _ a1) b0)) (by lib_ring)
theorem mul_ge1 (h1 : O.le K.zero K.one) (a b : R) (a1 : O.le K.one a) (b1 : O.le K.one b) : O.le K.one (K.mul a b) :=
  of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a1) (O.mul_nonneg _ _ (O.le_trans _ _ _ h1 a1) (to_sub K O _ _ b1))) (by lib_ring)

section
variable (v v' : V3 R) (i i' : R) (i0 : O.le K.zero i) (i0' : O.le K.zero i') (h : K.mul (sv K v) i = K.one) (h' : K.mul (sv K v') i' = K.one)

include i0 i0' h h' in
/-- **from above** -/
theorem cy_up : O.le (K.add K.one (K.neg (S K (cy K v i) (cy K v' i')))) (K.add (nr K (df K v v')) (nr K (df K v v'))) := by
  rw [cy_two K v v' i i' h h']
  have d := nn_add K O _ _ (nr_nn K O (df K v v')) (nr_nn K O (df K v v'))
  have a := to_sub K O _ _ (mul_le1 K O i i' i0' (i_le K O v i i0 h) (i_le K O v' i' i0' h'))
  generalize K.add (nr K (df K v v')) (nr K (df K v v')) = t at d ⊢
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ a d) (by lib_ring)

include i0 i0' h h' in
/-- **from below** -/
theorem cy_lo (h1 : O.le K.zero K.one) (r : R) (hr : O.le (nr K v) r) (hr' : O.le (nr K v') r) :
    O.le (K.add (nr K (df K v v')) (nr K (df K v v'))) (K.mul (K.mul (K.add K.one r) (K.add K.one r)) (K.add K.one (K.neg (S K (cy K v i) (cy K v' i'))))) := by
  rw [cy_two K v v' i i' h h']
  have d := nn_add K O _ _ (nr_nn K O (df K v v')) (nr_nn K O (df K v v'))
  have a := to_sub K O _ _ (mul_ge1 K O h1 _ _ (i_ge K O v i r i0 h hr) (i_ge K O v' i' r i0' h' hr'))
  generalize K.add (nr K (df K v v')) (nr K (df K v v')) = t at d ⊢
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ a d) (by lib_ring)
end

end CayLink
#print axioms CayLink.nr_e
#print axioms CayLink.S_e
#print axioms CayLink.cy_un
#print axioms CayLink.cy_df
#print axioms CayLink.cy_two
#print axioms CayLink.cy_on
#print axioms CayLink.nr_nn
#print axioms CayLink.i_le
#print axioms CayLink.i_ge
#print axioms CayLink.mul_le1
#print axioms CayLink.mul_ge1
#print axioms CayLink.cy_up
#print axioms CayLink.cy_lo
