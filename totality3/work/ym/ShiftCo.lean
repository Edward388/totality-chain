/-
  ym/ShiftCo — T45, CL1-b3 (Band0, region of BandP, step 47m-15bq): the coordinate of a link which is moved by a point of the grid.
  t = u(v) is the point of Cayley with |v| ≤ r (ym/CayLink), y a unit quaternion with |y − 1| ≤ s.  The coordinate of t y is ℓ = 2 v + Im y.
    cy_m1    |t − 1| ≤ 2 r
    cy_er    |t − 1 − 2 v| ≤ 2 r²
    im_er    |y − 1 − Im y| ≤ s²
    co       |2 v + Im y| ≤ 2 r + s
    mv       |t y − 1| ≤ 2 r + s + 2 r s
    er       **|t y − 1 − ℓ| ≤ 2 r s + 2 r² + s²**
  ℓ is affine in v: at the points v of a grid the form of ym/FixBase is the value at a point of the grid with a constant shift, and the error is of second
  order.  Haar measure is invariant under the motion by t, so no density appears.  The sum over the plaquettes of a box is not treated here.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.CayLink
import ym.FixBase

namespace ShiftCo

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open CayLink (cy sv nr_nn i_le cy_un cy_df)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 2 v -/
def lv (v : V3 R) : H4 R := ⟨K.zero, ⟨K.add v.x v.x, K.add v.y v.y, K.add v.z v.z⟩⟩
/-- the vector part -/
def im (y : H4 R) : H4 R := ⟨K.zero, y.v⟩
/-- the coordinate -/
def co (v : V3 R) (y : H4 R) : H4 R := qa K (lv K v) (im K y)

section
variable (v : V3 R) (i r : R) (h : K.mul (sv K v) i = K.one) (i0 : O.le K.zero i) (hr : O.le K.zero r) (hv : O.le (nr K v) (K.mul r r))

include h i0 hr hv in
theorem cy_m1 : Nb K O (m1 K (cy K v i)) (K.add r r) := by
  refine ⟨nn_add K O _ _ hr hr, ?_⟩
  rw [qn_m1 K _ (cy_un K v i h), cy_df K v i h]
  have n := nr_nn K O v
  have j := i_le K O v i i0 h
  have a := O.mul_nonneg _ _ n (to_sub K O _ _ j)
  have b := to_sub K O _ _ hv
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ a a) (nn_add K O _ _ a a)) (nn_add K O _ _ (nn_add K O _ _ b b) (nn_add K O _ _ b b))) ?_
  generalize nr K v = m
  lib_ring

include h in
theorem qn_er : qn K (qa K (m1 K (cy K v i)) (qg K (lv K v))) = K.mul (K.add (K.add i i) (K.add i i)) (K.mul (nr K v) (nr K v)) := by
  have e : qn K (qa K (m1 K (cy K v i)) (qg K (lv K v))) = K.add (K.mul (K.add K.one (K.neg (cy K v i).w)) (K.add K.one (K.neg (cy K v i).w)))
      (K.mul (K.mul (K.add (K.add i i) (K.neg (K.add K.one K.one))) (K.add (K.add i i) (K.neg (K.add K.one K.one)))) (nr K v)) := by
    cases v with | mk x y z =>
    dsimp only [qn, nr, dot, qa, m1, qg, qo, cy, lv, ad, ng]
    lib_ring
  rw [e, cy_df K v i h]
  have q : K.add (K.add i i) (K.neg (K.add K.one K.one)) = K.neg (K.mul (K.add i i) (nr K v)) := by
    refine (congrArg (fun t => K.add (K.add i i) (K.neg (K.add t t))) h.symm).trans ?_
    unfold sv
    generalize nr K v = m
    lib_ring
  rw [q]
  have q2 : K.mul (K.add (K.add i i) (K.add i i)) (K.mul (nr K v) (nr K v)) = K.mul (K.mul (sv K v) i) (K.mul (K.add (K.add i i) (K.add i i)) (K.mul (nr K v) (nr K v))) := by
    rw [h, K.one_mul]
  rw [q2]
  unfold sv
  generalize nr K v = m
  lib_ring

include h i0 hr hv in
theorem cy_er : Nb K O (qa K (m1 K (cy K v i)) (qg K (lv K v))) (K.add (K.mul r r) (K.mul r r)) := by
  have r2 := O.mul_nonneg _ _ hr hr
  refine ⟨nn_add K O _ _ r2 r2, ?_⟩
  rw [qn_er K v i h]
  have n := nr_nn K O v
  have j := i_le K O v i i0 h
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ n n) (to_sub K O _ _ j)
  have b := to_sub K O _ _ (mul_sq K O _ _ _ _ n r2 hv hv)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ a a) (nn_add K O _ _ a a)) (nn_add K O _ _ (nn_add K O _ _ b b) (nn_add K O _ _ b b))) ?_
  generalize nr K v = m
  lib_ring

include hr hv in
theorem lv_nb : Nb K O (lv K v) (K.add r r) := by
  refine ⟨nn_add K O _ _ hr hr, ?_⟩
  have b := to_sub K O _ _ hv
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ b b) (nn_add K O _ _ b b)) ?_
  cases v with | mk x y z =>
  dsimp only [qn, nr, dot, lv]
  lib_ring
end

section
variable (y : H4 R) (s : R) (u : qn K y = K.one) (hs : Nb K O (m1 K y) s)

include hs in
theorem im_nb : Nb K O (im K y) s := by
  refine ⟨hs.1, O.le_trans _ _ _ (of_cert K O _ _ _ (TwistGap.sq0 K O (K.add y.w (K.neg K.one))) ?_) hs.2⟩
  cases y with | mk w t =>
  cases t
  dsimp only [qn, nr, dot, im, m1, qa, qg, qo, ad, ng]
  lib_ring

include u hs in
theorem im_er : Nb K O (qa K (m1 K y) (qg K (im K y))) (K.mul s s) := by
  have s2 := O.mul_nonneg _ _ hs.1 hs.1
  refine ⟨s2, ?_⟩
  have e : qn K (qa K (m1 K y) (qg K (im K y))) = K.mul (K.add K.one (K.neg y.w)) (K.add K.one (K.neg y.w)) := by
    cases y with | mk w t =>
    cases t
    dsimp only [qn, nr, dot, im, m1, qa, qg, qo, ad, ng]
    lib_ring
  rw [e]
  have q := hs.2
  have n := qn0 K O (m1 K y)
  rw [qn_m1 K y u] at q n
  generalize K.add K.one (K.neg y.w) = d at q n ⊢
  have a := mul_sq K O _ _ _ _ n s2 q q
  have c := TwistGap.sq0 K O d
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ c c) c) ?_) a
  lib_ring
end

theorem m1_mul (t y : H4 R) : m1 K (qm K t y) = qa K (qa K (m1 K t) (m1 K y)) (qm K (m1 K t) (m1 K y)) := by
  cases t with | mk a0 a =>
  cases a
  cases y with | mk b0 b =>
  cases b
  apply h4_ext <;> (dsimp only [m1, qa, qg, qo, qm, dot, cr, sc, ad, ng]; lib_ring)

theorem split (t y l k : H4 R) : qa K (m1 K (qm K t y)) (qg K (qa K l k)) = qa K (qa K (qm K (m1 K t) (m1 K y)) (qa K (m1 K t) (qg K l))) (qa K (m1 K y) (qg K k)) := by
  rw [m1_mul]
  generalize m1 K t = p
  generalize m1 K y = q
  generalize qm K p q = m
  cases p with | mk a0 a =>
  cases a
  cases q with | mk b0 b =>
  cases b
  cases m with | mk c0 c =>
  cases c
  cases l with | mk d0 d =>
  cases d
  cases k with | mk e0 e =>
  cases e
  apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)

section
variable (rt : Rt K O) (v : V3 R) (i r : R) (h : K.mul (sv K v) i = K.one) (i0 : O.le K.zero i) (hr : O.le K.zero r) (hv : O.le (nr K v) (K.mul r r))
variable (y : H4 R) (s : R) (u : qn K y = K.one) (hs : Nb K O (m1 K y) s)

include rt hr hv hs in
/-- **the size of the coordinate** -/
theorem co_nb : Nb K O (co K v y) (K.add (K.add r r) s) := nb_add K O rt _ _ _ _ (lv_nb K O v r hr hv) (im_nb K O y s hs)

include rt h i0 hr hv hs in
/-- the size of the moved link -/
theorem mv : Nb K O (m1 K (qm K (cy K v i) y)) (K.add (K.add (K.add r r) s) (K.mul (K.add r r) s)) := by
  rw [m1_mul]
  have a := cy_m1 K O v i r h i0 hr hv
  exact nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ a hs) (nb_mul K O _ _ _ _ a hs)

include rt h i0 hr hv u hs in
/-- **the error of the coordinate** -/
theorem er : Nb K O (qa K (m1 K (qm K (cy K v i) y)) (qg K (co K v y))) (K.add (K.add (K.mul (K.add r r) s) (K.add (K.mul r r) (K.mul r r))) (K.mul s s)) := by
  unfold co
  rw [split]
  exact nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (nb_mul K O _ _ _ _ (cy_m1 K O v i r h i0 hr hv) hs) (cy_er K O v i r h i0 hr hv)) (im_er K O y s u hs)
end

end ShiftCo
#print axioms ShiftCo.cy_m1
#print axioms ShiftCo.qn_er
#print axioms ShiftCo.cy_er
#print axioms ShiftCo.lv_nb
#print axioms ShiftCo.im_nb
#print axioms ShiftCo.im_er
#print axioms ShiftCo.m1_mul
#print axioms ShiftCo.split
#print axioms ShiftCo.co_nb
#print axioms ShiftCo.mv
#print axioms ShiftCo.er
