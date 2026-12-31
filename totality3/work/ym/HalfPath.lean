/-
  ym/HalfPath — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 37): a rational path from 1 to a unit quaternion.
  For g = (w, v) with w ≠ -1 put u = v/(1 + w), the tangent of the half angle, m = |u|² = (1 - w)/(1 + w), and
    pt s = ((1 - s² m)/(1 + s² m), 2 s u/(1 + s² m)).
    pt_un      pt s is a unit quaternion
    pt0, pt1   pt 0 = 1 and pt 1 = g
    pt_cm      the points of the path commute
    pt_dp      **1 - re pt s ≤ t² and |vector part|² ≤ t² for 0 ≤ s ≤ 1 when 4 m ≤ t²**
    pt_ds      **1 - re (pt s · (pt r)*) ≤ 2 m (s - r)²**
  So T equal steps cost 2 m/T² each, and no square root is taken.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SliceLoss

namespace HalfPath

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum PlaqMove

theorem ge1 (x : Q) (h : ratO.le ratR.zero x) : ratO.le ratR.one (ratR.add ratR.one x) := of_cert ratR ratO _ _ _ h (by lib_ring)

/-- the denominator 1 + s² m -/
def dn (m s : Q) : Q := ratR.add ratR.one (ratR.mul (ratR.mul s s) m)
/-- the point for the half angle vector u -/
def pt (u : V3 Q) (s : Q) : H4 Q :=
  ⟨ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul s s) (nr ratR u)))) (invQ (dn (nr ratR u) s)), sc ratR (ratR.mul (ratR.add s s) (invQ (dn (nr ratR u) s))) u⟩

theorem nr_sc (c : Q) (u : V3 Q) : nr ratR (sc ratR c u) = ratR.mul (ratR.mul c c) (nr ratR u) := by
  dsimp only [nr, dot, sc]
  lib_ring
theorem dot_sc (c d : Q) (u : V3 Q) : dot ratR (sc ratR c u) (ng ratR (sc ratR d u)) = ratR.neg (ratR.mul (ratR.mul c d) (nr ratR u)) := by
  dsimp only [nr, dot, sc, ng]
  lib_ring

variable (u : V3 Q)

theorem m0 : ratO.le ratR.zero (nr ratR u) := nr0 ratR ratO u
theorem sm0 (s : Q) : ratO.le ratR.zero (ratR.mul (ratR.mul s s) (nr ratR u)) := ratO.mul_nonneg _ _ (SphPos.sq0 s) (m0 u)
theorem di (s : Q) : ratR.mul (dn (nr ratR u) s) (invQ (dn (nr ratR u) s)) = ratR.one ∧ ratO.le ratR.zero (invQ (dn (nr ratR u) s)) := by
  have p := HomPos.pos_ge _ (ge1 _ (sm0 u s))
  exact ⟨mul_invQ _ p.2, (SphPos.inv_pos _ p).1⟩
/-- the inverse of the denominator is at most 1 -/
theorem di1 (s : Q) : ratO.le (invQ (dn (nr ratR u) s)) ratR.one := by
  obtain ⟨e, i0⟩ := di u s
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (sm0 u s) i0) ?_
  unfold dn at *
  generalize invQ (ratR.add ratR.one (ratR.mul (ratR.mul s s) (nr ratR u))) = i at *
  rw [← e]
  lib_ring

/-- **unit length** -/
theorem pt_un (s : Q) : qn ratR (pt u s) = ratR.one := by
  obtain ⟨e, _⟩ := di u s
  show ratR.add (ratR.mul (ratR.mul _ _) (ratR.mul _ _)) (nr ratR (sc ratR _ u)) = ratR.one
  rw [nr_sc]
  unfold dn at *
  generalize invQ (ratR.add ratR.one (ratR.mul (ratR.mul s s) (nr ratR u))) = i at *
  generalize nr ratR u = m at *
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul s s) m)) i) (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul s s) m)) i)) (by lib_ring) ?_
  rw [e]
  lib_ring

/-- **the path starts at 1** -/
theorem pt0 : pt u ratR.zero = qo ratR := by
  obtain ⟨e, _⟩ := di u ratR.zero
  have e' : invQ (dn (nr ratR u) ratR.zero) = ratR.one := by
    rw [← e]
    unfold dn
    lib_ring
  unfold pt
  rw [e']
  cases u with | mk a b c =>
  show H4.mk _ (V3.mk _ _ _) = H4.mk ratR.one (V3.mk ratR.zero ratR.zero ratR.zero)
  congr 1
  · lib_ring
  · dsimp only [sc]
    congr 1 <;> lib_ring

/-- **the points commute** -/
theorem pt_cm (s r : Q) : qm ratR (pt u s) (qc ratR (pt u r)) = qm ratR (qc ratR (pt u r)) (pt u s) := by
  unfold pt
  generalize ratR.mul (ratR.add s s) (invQ (dn (nr ratR u) s)) = c
  generalize ratR.mul (ratR.add r r) (invQ (dn (nr ratR u) r)) = d
  generalize ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul s s) (nr ratR u)))) (invQ (dn (nr ratR u) s)) = p
  generalize ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul r r) (nr ratR u)))) (invQ (dn (nr ratR u) r)) = q
  cases u with | mk a b c' =>
  dsimp only [qm, qc, dot, ad, ng, sc, cr]
  congr 1
  · lib_ring
  · congr 1 <;> lib_ring

/-- **the size of the displacements** -/
theorem pt_dp (s t : Q) (s0 : ratO.le ratR.zero s) (s1 : ratO.le s ratR.one) (h : ratO.le (ratR.mul (SU2Char.cN ratR 4) (nr ratR u)) (ratR.mul t t)) : Dp ratR ratO t (pt u s) := by
  obtain ⟨e, i0⟩ := di u s
  have i1 := di1 u s
  have mm := m0 u
  have ss : ratO.le (ratR.mul s s) ratR.one := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ s1) (ratO.mul_nonneg _ _ s0 (to_sub ratR ratO _ _ s1))) (by lib_ring)
  have h4 : ratO.le (ratR.mul (SU2Char.cN ratR 4) (ratR.mul (ratR.mul s s) (nr ratR u))) (ratR.mul t t) := by
    refine ratO.le_trans _ _ _ ?_ h
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn 4) (ratO.mul_nonneg _ _ mm (to_sub ratR ratO _ _ ss))) ?_
    generalize SU2Char.cN ratR 4 = z
    lib_ring
  have x0 := sm0 u s
  have h4' : ratR.mul (SU2Char.cN ratR 4) (ratR.mul (ratR.mul s s) (nr ratR u)) = ratR.add (ratR.add (ratR.mul (ratR.mul s s) (nr ratR u)) (ratR.mul (ratR.mul s s) (nr ratR u))) (ratR.add (ratR.mul (ratR.mul s s) (nr ratR u)) (ratR.mul (ratR.mul s s) (nr ratR u))) := by
    show ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _ = _
    lib_ring
  rw [h4'] at h4
  refine ⟨pt_un u s, ratO.le_trans _ _ _ ?_ h4, ratO.le_trans _ _ _ ?_ h4⟩
  · show ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul s s) (nr ratR u)))) (invQ (dn (nr ratR u) s))))) _
    unfold dn at *
    generalize ratR.mul (ratR.mul s s) (nr ratR u) = x at *
    generalize invQ (ratR.add ratR.one x) = i at *
    have k := ratO.mul_nonneg _ _ x0 (to_sub ratR ratO _ _ i1)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k k) (nn_add ratR ratO _ _ x0 x0)) ?_
    refine Eq.trans (b := ratR.add (ratR.add (ratR.add (ratR.mul x (ratR.add ratR.one (ratR.neg i))) (ratR.mul x (ratR.add ratR.one (ratR.neg i)))) (ratR.add x x)) (ratR.add (ratR.mul (ratR.add ratR.one x) i) (ratR.neg ratR.one))) (by lib_ring) ?_
    rw [e]
    lib_ring
  · show ratO.le (nr ratR (sc ratR (ratR.mul (ratR.add s s) (invQ (dn (nr ratR u) s))) u)) _
    rw [nr_sc]
    generalize invQ (dn (nr ratR u) s) = i at *
    have q : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul i i))) := ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ i1) (ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ i1))) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
    have k := ratO.mul_nonneg _ _ x0 q
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k k) (nn_add ratR ratO _ _ k k)) ?_
    generalize nr ratR u = m
    lib_ring

/-- **the distance of two points** -/
theorem pt_ds (s r : Q) : ratO.le (ratR.add ratR.one (ratR.neg (qm ratR (pt u s) (qc ratR (pt u r))).w)) (ratR.mul (ratR.add (nr ratR u) (nr ratR u)) (ratR.mul (ratR.add s (ratR.neg r)) (ratR.add s (ratR.neg r)))) := by
  obtain ⟨e, i0⟩ := di u s
  obtain ⟨f, j0⟩ := di u r
  have i1 := di1 u s
  have j1 := di1 u r
  have mm := m0 u
  show ratO.le (ratR.add ratR.one (ratR.neg (ratR.add (ratR.mul (ratR.mul _ _) (ratR.mul _ _)) (ratR.neg (dot ratR (sc ratR _ u) (ng ratR (sc ratR _ u))))))) _
  rw [dot_sc]
  unfold dn at *
  generalize invQ (ratR.add ratR.one (ratR.mul (ratR.mul s s) (nr ratR u))) = i at *
  generalize invQ (ratR.add ratR.one (ratR.mul (ratR.mul r r) (nr ratR u))) = j at *
  generalize nr ratR u = m at *
  have q : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul i j))) := ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ i1) (ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ j1))) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  have k := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ mm mm) (SphPos.sq0 (ratR.add s (ratR.neg r)))) q
  refine of_cert ratR ratO _ _ _ k ?_
  have one : ratR.one = ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul s s) m)) i) (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul r r) m)) j) := by
    rw [e, f]
    lib_ring
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.add m m) (ratR.mul (ratR.add s (ratR.neg r)) (ratR.add s (ratR.neg r)))) (ratR.neg (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul s s) m)) i) (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul r r) m)) j))
    (ratR.neg (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul s s) m))) i) (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul r r) m))) j)) (ratR.mul (ratR.mul (ratR.mul (ratR.add s s) i) (ratR.mul (ratR.add r r) j)) m)))))) ?_ (by lib_ring)
  rw [← one]
  lib_ring

/-! ## the half angle -/

variable (g : H4 Q) (hg : qn ratR g = ratR.one) (hw : YMChain.Pos ratR ratO (ratR.add ratR.one g.w))

/-- the tangent of the half angle -/
def ha : V3 Q := sc ratR (invQ (ratR.add ratR.one g.w)) g.v

include hg hw in
/-- (1 + w) m = 1 - w -/
theorem ha_m : ratR.mul (ratR.add ratR.one g.w) (nr ratR (ha g)) = ratR.add ratR.one (ratR.neg g.w) := by
  have e : ratR.mul (ratR.add ratR.one g.w) (invQ (ratR.add ratR.one g.w)) = ratR.one := mul_invQ _ hw.2
  unfold ha
  rw [nr_sc]
  have n : nr ratR g.v = ratR.mul (ratR.add ratR.one g.w) (ratR.add ratR.one (ratR.neg g.w)) := by
    have h : ratR.add (ratR.mul g.w g.w) (nr ratR g.v) = ratR.one := hg
    generalize nr ratR g.v = x at *
    refine Eq.trans (b := ratR.add (ratR.add (ratR.mul g.w g.w) x) (ratR.neg (ratR.mul g.w g.w))) (by lib_ring) ?_
    rw [h]
    lib_ring
  rw [n]
  generalize invQ (ratR.add ratR.one g.w) = i at *
  generalize g.w = w at *
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one w) i) (ratR.mul (ratR.add ratR.one w) i)) (ratR.add ratR.one (ratR.neg w))) (by lib_ring) ?_
  rw [e]
  lib_ring

include hg hw in
/-- **the path ends at g** -/
theorem pt1 : pt (ha g) ratR.one = g := by
  have a := ha_m g hg hw
  have e : ratR.mul (ratR.add ratR.one g.w) (invQ (ratR.add ratR.one g.w)) = ratR.one := mul_invQ _ hw.2
  obtain ⟨d, _⟩ := di (ha g) ratR.one
  have two : ratR.mul (ratR.add ratR.one g.w) (dn (nr ratR (ha g)) ratR.one) = ratR.add ratR.one ratR.one := by
    unfold dn
    refine Eq.trans (b := ratR.add (ratR.add ratR.one g.w) (ratR.mul (ratR.add ratR.one g.w) (nr ratR (ha g)))) (by lib_ring) ?_
    rw [a]
    lib_ring
  -- twice the inverse of the denominator is 1 + w
  have k : ratR.add (invQ (dn (nr ratR (ha g)) ratR.one)) (invQ (dn (nr ratR (ha g)) ratR.one)) = ratR.add ratR.one g.w := by
    refine Eq.trans (b := ratR.mul (ratR.add ratR.one ratR.one) (invQ (dn (nr ratR (ha g)) ratR.one))) (by lib_ring) ?_
    rw [← two, show ∀ a b c : Q, ratR.mul (ratR.mul a b) c = ratR.mul a (ratR.mul b c) from fun a b c => by lib_ring, d]
    lib_ring
  have w1 : ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul ratR.one ratR.one) (nr ratR (ha g))))) (invQ (dn (nr ratR (ha g)) ratR.one)) = g.w := by
    have d' : ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul ratR.one ratR.one) (nr ratR (ha g)))) (invQ (dn (nr ratR (ha g)) ratR.one)) = ratR.one := d
    generalize invQ (dn (nr ratR (ha g)) ratR.one) = i at *
    generalize nr ratR (ha g) = m at *
    refine Eq.trans (b := ratR.add (ratR.add i i) (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul ratR.one ratR.one) m)) i))) (by lib_ring) ?_
    rw [d', k]
    lib_ring
  have v1 : ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (invQ (dn (nr ratR (ha g)) ratR.one))) (invQ (ratR.add ratR.one g.w)) = ratR.one := by
    refine Eq.trans (b := ratR.mul (ratR.add (invQ (dn (nr ratR (ha g)) ratR.one)) (invQ (dn (nr ratR (ha g)) ratR.one))) (invQ (ratR.add ratR.one g.w))) (by lib_ring) ?_
    rw [k]
    exact e
  have sv : sc ratR (ratR.mul (ratR.add ratR.one ratR.one) (invQ (dn (nr ratR (ha g)) ratR.one))) (ha g) = g.v := by
    generalize ratR.mul (ratR.add ratR.one ratR.one) (invQ (dn (nr ratR (ha g)) ratR.one)) = c at *
    unfold ha
    generalize invQ (ratR.add ratR.one g.w) = i at *
    have x : ∀ z : Q, ratR.mul c (ratR.mul i z) = z := fun z => by
      refine Eq.trans (b := ratR.mul (ratR.mul c i) z) (by lib_ring) ?_
      rw [v1, ratR.one_mul]
    show V3.mk _ _ _ = V3.mk g.v.x g.v.y g.v.z
    dsimp only [sc]
    rw [x, x, x]
  show H4.mk _ _ = H4.mk g.w g.v
  exact congr (congrArg H4.mk w1) sv

end HalfPath

#print axioms HalfPath.pt_un
#print axioms HalfPath.pt0
#print axioms HalfPath.pt1
#print axioms HalfPath.pt_cm
#print axioms HalfPath.pt_dp
#print axioms HalfPath.pt_ds
