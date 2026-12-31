/-
  ym/AxisNear — T45, CL1-b3 (Band0, region of BandP, step 47m-15cj): nearly commuting unit quaternions have nearly the same axis.
    com_d    |a b (b a)* − 1|² = |a b − b a|² = 4 |a × b|², a × b the vector product of the vector parts
    conj     the size of the commutator does not change under conjugation
    perp     **if the commutator has size ≤ k and a is within d of the third axis, then 2 a₃² (b₁² + b₂²) ≤ k + 4 d**
    perp_r   so for a₃² ≥ r the distance of b to the torus of the third axis is at most (k + 4 d) / (2 r)
  With ym/TorFlat: if one holonomy of a configuration of small action is not near the center, all four are near one torus.  The choice of the axis among finitely many
  is not made here; BandP, Band0 and T45 stay open.  Over every ordered commutative ring, no division.  Lean 4 core only, no axioms.
-/
import ym.TorFlat
import ym.FlatCel

namespace AxisNear

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift
open GaugeNear (di)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the square of the distance of b to the third axis -/
def ps (b : H4 R) : R := K.add (K.mul b.v.x b.v.x) (K.mul b.v.y b.v.y)

/-- the size of the commutator -/
def cm (a b : H4 R) : R := df K (qm K (qm K a b) (qc K (qm K b a)))

theorem df_1 (q : H4 R) : df K q = qn K (di K q (qo K)) := by
  cases q with | mk x v =>
  cases v
  dsimp only [SheetSum.df, SheetSum.dl, di, SheetSum.qa, SheetSum.qg, qo, qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]

theorem df_d (a b : H4 R) (hb : qn K b = K.one) : df K (qm K a (qc K b)) = qn K (di K a b) := by
  rw [df_1, ← RectStokes.inv_r K b hb]
  exact NearStep.di_r K (qc K b) a b ((RectStokes.qn_qc K b).trans hb)

/-- **the commutator is twice the vector product** -/
theorem com_d (a b : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) :
    cm K a b = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add
      (K.mul (K.add (K.mul a.v.y b.v.z) (K.neg (K.mul a.v.z b.v.y))) (K.add (K.mul a.v.y b.v.z) (K.neg (K.mul a.v.z b.v.y))))
      (K.mul (K.add (K.mul a.v.z b.v.x) (K.neg (K.mul a.v.x b.v.z))) (K.add (K.mul a.v.z b.v.x) (K.neg (K.mul a.v.x b.v.z)))))
      (K.mul (K.add (K.mul a.v.x b.v.y) (K.neg (K.mul a.v.y b.v.x))) (K.add (K.mul a.v.x b.v.y) (K.neg (K.mul a.v.y b.v.x))))) := by
  unfold cm
  rw [df_d K _ _ (un_mul K _ _ hb ha)]
  cases a with | mk a0 a =>
  cases a
  cases b with | mk b0 b =>
  cases b
  dsimp only [di, SheetSum.qa, SheetSum.qg, qm, qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng, TwistGap.cr, TwistGap.sc]
  lib_ring

/-- the commutator of the conjugates -/
theorem conj (g a b : H4 R) (hg : qn K g = K.one) : cm K (cj K g a) (cj K g b) = cm K a b := by
  have c : ∀ x : H4 R, qc K (cj K g x) = cj K g (qc K x) := fun x => by
    unfold RectStokes.cj
    rw [qc_qm, qc_qm, TorusComb.qcc, qm_assoc]
  unfold cm
  rw [cj_mul K g _ _ hg, cj_mul K g _ _ hg, c, cj_mul K g _ _ hg]
  exact df_conj K g _ hg

/-- **nearly commuting: the distance of b to the axis of a** -/
theorem perp (a b : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) (k d : R) (hk : O.le (cm K a b) k) (hd : O.le (ps K a) d) :
    O.le (K.mul (K.add K.one K.one) (K.mul (K.mul a.v.z a.v.z) (ps K b))) (K.add k (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)) := by
  rw [com_d K a b ha hb] at hk
  have s := TwistGap.sq0 K O
  have p2 : ∀ x, O.le K.zero x → O.le K.zero (K.add x x) := fun x h => nn_add K O _ _ h h
  -- b₃² ≤ 1
  have b3 : O.le (K.mul b.v.z b.v.z) K.one := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (s b.w) (nn_add K O _ _ (s b.v.x) (s b.v.y))) ?_
    rw [← hb]
    cases b with | mk b0 b =>
    cases b
    dsimp only [qn, TwistGap.nr, TwistGap.dot]
    lib_ring
  have a0 : O.le K.zero (ps K a) := nn_add K O _ _ (s a.v.x) (s a.v.y)
  have q1 := O.mul_nonneg _ _ a0 (to_sub K O _ _ b3)
  have q2 := to_sub K O _ _ hd
  -- (u + v)² + (u − v)² = 2 u² + 2 v²
  have r1 := s (K.add (K.add (K.mul a.v.z b.v.x) (K.neg (K.mul a.v.x b.v.z))) (K.neg (K.mul a.v.x b.v.z)))
  have r2 := s (K.add (K.add (K.mul a.v.z b.v.y) (K.neg (K.mul a.v.y b.v.z))) (K.neg (K.mul a.v.y b.v.z)))
  have r3 := s (K.add (K.mul a.v.x b.v.y) (K.neg (K.mul a.v.y b.v.x)))
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hk) (nn_add K O _ _ (nn_add K O _ _ (p2 _ (p2 _ q1)) (p2 _ (p2 _ q2))) (nn_add K O _ _ (p2 _ (nn_add K O _ _ r1 r2)) (p2 _ (p2 _ r3))))) ?_
  unfold ps
  generalize a.v.x = x1
  generalize a.v.y = x2
  generalize a.v.z = x3
  generalize b.v.x = y1
  generalize b.v.y = y2
  generalize b.v.z = y3
  lib_ring

/-- the same with a bound of a₃² from below -/
theorem perp_r (a b : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) (k d r : R) (hk : O.le (cm K a b) k) (hd : O.le (ps K a) d) (hr : O.le r (K.mul a.v.z a.v.z)) :
    O.le (K.mul (K.add K.one K.one) (K.mul r (ps K b))) (K.add k (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)) := by
  have s := TwistGap.sq0 K O
  have b0 : O.le K.zero (ps K b) := nn_add K O _ _ (s b.v.x) (s b.v.y)
  have q := O.mul_nonneg _ _ (to_sub K O _ _ hr) b0
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (nn_add K O _ _ q q) ?_) (perp K O a b ha hb k d hk hd)
  generalize ps K b = p
  generalize K.mul a.v.z a.v.z = z
  lib_ring

end AxisNear
#print axioms AxisNear.df_1
#print axioms AxisNear.df_d
#print axioms AxisNear.com_d
#print axioms AxisNear.conj
#print axioms AxisNear.perp
#print axioms AxisNear.perp_r
