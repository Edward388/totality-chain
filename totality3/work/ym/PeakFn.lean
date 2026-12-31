/-
  ym/PeakFn — T45, CL1-b3 (Band0, region of BandP, step 47m-15ea): **the function of the cell on one link between two products of functions with one peak**.
  ym/PeakSum asks for a function which is even, ≥ 0 and falls on [0, ∞).  Here it is F(t) = 1/(1 + κ t²), written with its inverse.  X is the number of the grid, c the coordinate
  of the point of the grid, u the coordinate of the link, r = (X − c)² is of the sixth order.
    ev, fa   F is even and falls
    one_up   1 − a ≤ (1 + e) F(X − u) with κ (1 + θ) = 1/4, a = (c − u)²/4 and e = (1 + 1/θ) r/4
    one_lo   F(X − u) ≤ (1 + e)/(1 + a) with κ = (1 + θ)/4
    up       **the function of the link is at most (1 + e)³ F F F, for all links u**
    lo       **and for links near 1 at least F F F up to a factor near 1**
  The sums over the grid are not taken here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkPeak

namespace PeakFn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 V3 qm qc qn)
open WedgeLoss (hf)
open BmpMean (zf hf0)
open LinkPeak (sq qa on qa_0 young Pr)
open GridIt (mm)

/-- 1 + κ t² -/
def dn (κ t : Q) : Q := ratR.add ratR.one (ratR.mul κ (ratR.mul t t))

/-- **two inverses** -/
theorem inv (a b ia ib m : Q) (ha : ratR.mul a ia = ratR.one) (hb : ratR.mul b ib = ratR.one) (a0 : ratO.le ratR.zero ia) (b0 : ratO.le ratR.zero ib) (h : ratO.le a (ratR.mul m b)) : ratO.le ib (ratR.mul m ia) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) (ratO.mul_nonneg _ _ a0 b0)) ?_
  refine (Eq.trans (b := ratR.add (ratR.mul (ratR.mul m ia) (ratR.mul b ib)) (ratR.neg (ratR.mul ib (ratR.mul a ia)))) (by lib_ring) ?_).symm
  rw [ha, hb]
  lib_ring

theorem ev (κ t : Q) : dn κ (ratR.neg t) = dn κ t := by
  unfold dn
  lib_ring

/-- the function falls -/
theorem fa (κ s t is it : Q) (κ0 : ratO.le ratR.zero κ) (hs : ratR.mul (dn κ s) is = ratR.one) (ht : ratR.mul (dn κ t) it = ratR.one) (s0 : ratO.le ratR.zero is) (t0 : ratO.le ratR.zero it)
    (h0 : ratO.le ratR.zero s) (h : ratO.le s t) : ratO.le it is := by
  have e := inv (dn κ s) (dn κ t) is it ratR.one hs ht s0 t0 (by
    have p := to_sub ratR ratO _ _ h
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ κ0 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ p p) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h0 p) (ratO.mul_nonneg _ _ h0 p)))) ?_
    unfold dn
    lib_ring)
  rw [ratR.one_mul] at e
  exact e

section
variable (c u X θ i d : Q) (θ0 : ratO.le ratR.zero θ) (i0 : ratO.le ratR.zero i) (h : ratR.mul θ i = ratR.one) (hr : ratO.le (sq X c) d)

theorem qq : ratO.le ratR.zero (ratR.mul hf hf) := ratO.mul_nonneg _ _ hf0 hf0

/-- (1 + 1/θ) d/4 -/
def ee : Q := ratR.mul (ratR.add ratR.one i) (ratR.mul (ratR.mul hf hf) d)

include i0 hr in
theorem ee_0 : ratO.le ratR.zero (ee i d) :=
  ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ RootLow.o1 i0) (ratO.mul_nonneg _ _ qq (ratO.le_trans _ _ _ (SphPos.sq0 _) hr))

include θ0 i0 h hr in
/-- **from above, one coordinate** -/
theorem one_up (κ F : Q) (κ0 : ratO.le ratR.zero κ) (hκ : ratR.mul κ (ratR.add ratR.one θ) = ratR.mul hf hf) (hF : ratR.mul (dn κ (ratR.add X (ratR.neg u))) F = ratR.one) (F0 : ratO.le ratR.zero F) :
    ratO.le (on (qa c u)) (ratR.mul (ratR.add ratR.one (ee i d)) F) := by
  have y := young (ratR.add c (ratR.neg u)) (ratR.add X (ratR.neg c)) θ i i0 h
  have y1 := ratO.mul_nonneg _ _ κ0 (to_sub ratR ratO _ _ y)
  have r0 : ratO.le ratR.zero (sq X c) := SphPos.sq0 _
  have i1 := nn_add ratR ratO _ _ RootLow.o1 i0
  have q0 := qq
  have a0 := qa_0 c u
  have e0 := ee_0 c X i d i0 hr
  -- κ ≤ 1/4
  have y2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ κ0 θ0) (ratO.mul_nonneg _ _ i1 r0)
  have y3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ i1 q0) (to_sub ratR ratO _ _ hr)
  have b : ratO.le (dn κ (ratR.add X (ratR.neg u))) (ratR.mul (ratR.add ratR.one (ee i d)) (ratR.add ratR.one (qa c u))) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ y1 y2) (nn_add ratR ratO _ _ y3 (ratO.mul_nonneg _ _ e0 a0))) ?_
    unfold dn ee qa sq
    rw [← hκ]
    lib_ring
  -- (1 − a)(1 + a) ≤ 1
  have t := ratO.mul_nonneg _ _ F0 (to_sub ratR ratO _ _ b)
  have a2 := ratO.mul_nonneg _ _ F0 (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ RootLow.o1 e0) (ratO.mul_nonneg _ _ a0 a0))
  -- 1 = F dn ≤ F (1 + e)(1 + a)
  have g : ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one (ee i d)) F) (ratR.add ratR.one (qa c u))) := by
    refine of_cert ratR ratO _ _ _ t ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ee i d)) F) (ratR.add ratR.one (qa c u))) (ratR.neg (ratR.mul (dn κ (ratR.add X (ratR.neg u))) F))) (by rw [hF]) ?_
    generalize dn κ (ratR.add X (ratR.neg u)) = x
    generalize ee i d = e
    generalize qa c u = a
    lib_ring
  have G0 := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ RootLow.o1 e0) F0
  generalize ratR.mul (ratR.add ratR.one (ee i d)) F = G at g G0 ⊢
  generalize qa c u = a at g a0 ⊢
  unfold on
  -- G − (1 − a) = (G (1 + a) − 1)(1 − a) + G a² when a ≤ 1; for a ≥ 1 the left side is ≥ 0
  cases ratO.le_total ratR.one a with
  | inl k => exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ G0 (to_sub ratR ratO _ _ k)) (by lib_ring)
  | inr k =>
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ g) (to_sub ratR ratO _ _ k)) (ratO.mul_nonneg _ _ G0 (ratO.mul_nonneg _ _ a0 a0))) ?_
    lib_ring

include θ0 i0 h hr in
/-- **from below, one coordinate** -/
theorem one_lo (F ia : Q) (hF : ratR.mul (dn (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.add X (ratR.neg u))) F = ratR.one) (F0 : ratO.le ratR.zero F)
    (ha : ratR.mul (ratR.add ratR.one (qa c u)) ia = ratR.one) (a0 : ratO.le ratR.zero ia) : ratO.le F (ratR.mul (ratR.add ratR.one (ee i d)) ia) := by
  refine inv _ _ ia F _ ha hF a0 F0 ?_
  have y := young (ratR.add X (ratR.neg u)) (ratR.add c (ratR.neg X)) θ i i0 h
  have y1 := ratO.mul_nonneg _ _ qq (to_sub ratR ratO _ _ y)
  have i1 := nn_add ratR ratO _ _ RootLow.o1 i0
  have y3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ i1 qq) (to_sub ratR ratO _ _ hr)
  have e0 := ee_0 c X i d i0 hr
  have t0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ RootLow.o1 θ0) qq) (SphPos.sq0 (ratR.add X (ratR.neg u)))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ y1 y3) (ratO.mul_nonneg _ _ e0 t0)) ?_
  unfold dn ee qa sq
  generalize hf = z
  lib_ring
end

/-- the three factors from above -/
theorem mul3 (a b c A B C m : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (c0 : ratO.le ratR.zero c) (ha : ratO.le a (ratR.mul m A)) (hb : ratO.le b (ratR.mul m B)) (hc : ratO.le c (ratR.mul m C)) :
    ratO.le (ratR.mul (ratR.mul a b) c) (ratR.mul (ratR.mul (ratR.mul m m) m) (ratR.mul (ratR.mul A B) C)) := by
  have a1 := ratO.le_trans _ _ _ a0 ha
  have b1 := ratO.le_trans _ _ _ b0 hb
  have c1 := ratO.le_trans _ _ _ c0 hc
  refine ratO.le_trans _ _ _ (mm _ _ _ _ (ratO.mul_nonneg _ _ a0 b0) c1 (mm _ _ _ _ a0 b1 ha hb) hc) (R2aAbs.leq ratR ratO _ _ (by lib_ring))

/-- **the last step from below**: 1/((1 + a)(1 + b)(1 + c)) against 1 − a₀ − a − b − c -/
theorem last (a b c a0 z ia ib ic g : Q) (ha : ratR.mul (ratR.add ratR.one a) ia = ratR.one) (hb : ratR.mul (ratR.add ratR.one b) ib = ratR.one) (hc : ratR.mul (ratR.add ratR.one c) ic = ratR.one)
    (a1 : ratO.le ratR.zero ia) (b1 : ratO.le ratR.zero ib) (c1 : ratO.le ratR.zero ic) (hz : ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one g) z) (ratR.mul (ratR.mul (ratR.add ratR.one a) (ratR.add ratR.one b)) (ratR.add ratR.one c)))) :
    ratO.le (ratR.mul (ratR.mul ia ib) ic) (ratR.mul (ratR.add ratR.one g) z) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ a1 b1) c1) (to_sub ratR ratO _ _ hz)) ?_
  refine (Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one g) z) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one a) ia) (ratR.mul (ratR.add ratR.one b) ib)) (ratR.mul (ratR.add ratR.one c) ic))) (ratR.neg (ratR.mul (ratR.mul ia ib) ic))) (by lib_ring) ?_).symm
  rw [ha, hb, hc]
  lib_ring

section
variable (c u : H4 Q) (hc : qn ratR c = ratR.one) (hu : qn ratR u = ratR.one) (X : V3 Q) (θ i d : Q) (θ0 : ratO.le ratR.zero θ) (i0 : ratO.le ratR.zero i) (h : ratR.mul θ i = ratR.one)
  (h1 : ratO.le (sq X.x c.v.x) d) (h2 : ratO.le (sq X.y c.v.y) d) (h3 : ratO.le (sq X.z c.v.z) d)

/-- a coordinate of a unit quaternion -/
theorem crd (c u : H4 Q) (hc : qn ratR c = ratR.one) (hu : qn ratR u = ratR.one) :
    ratO.le ratR.zero (on (qa c.v.x u.v.x)) ∧ ratO.le ratR.zero (on (qa c.v.y u.v.y)) ∧ ratO.le ratR.zero (on (qa c.v.z u.v.z)) := by
  rw [LinkPeak.qn_e] at hc hu
  have s := SphPos.sq0
  have p3 : ∀ a b c : Q, ratO.le ratR.zero (ratR.add (ratR.mul a a) (ratR.add (ratR.mul b b) (ratR.mul c c))) := fun a b c => nn_add ratR ratO _ _ (s a) (nn_add ratR ratO _ _ (s b) (s c))
  refine ⟨LinkPeak.qa_1 _ _ _ _ (Eq.trans ?_ hc) (Eq.trans ?_ hu) (p3 c.w c.v.y c.v.z) (p3 u.w u.v.y u.v.z), LinkPeak.qa_1 _ _ _ _ (Eq.trans ?_ hc) (Eq.trans ?_ hu) (p3 c.w c.v.x c.v.z) (p3 u.w u.v.x u.v.z),
    LinkPeak.qa_1 _ _ _ _ (Eq.trans ?_ hc) (Eq.trans ?_ hu) (p3 c.w c.v.x c.v.y) (p3 u.w u.v.x u.v.y)⟩ <;> lib_ring

include hc hu θ0 i0 h h1 h2 h3 in
/-- **one link from above** -/
theorem up (κ F1 F2 F3 : Q) (κ0 : ratO.le ratR.zero κ) (hκ : ratR.mul κ (ratR.add ratR.one θ) = ratR.mul hf hf)
    (e1 : ratR.mul (dn κ (ratR.add X.x (ratR.neg u.v.x))) F1 = ratR.one) (e2 : ratR.mul (dn κ (ratR.add X.y (ratR.neg u.v.y))) F2 = ratR.one) (e3 : ratR.mul (dn κ (ratR.add X.z (ratR.neg u.v.z))) F3 = ratR.one)
    (f1 : ratO.le ratR.zero F1) (f2 : ratO.le ratR.zero F2) (f3 : ratO.le ratR.zero F3) :
    ratO.le (zf (qm ratR (qc ratR c) u).w) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ee i d)) (ratR.add ratR.one (ee i d))) (ratR.add ratR.one (ee i d))) (ratR.mul (ratR.mul F1 F2) F3)) := by
  obtain ⟨g1, g2, g3⟩ := crd c u hc hu
  exact ratO.le_trans _ _ _ (LinkPeak.upper c u hc hu) (mul3 _ _ _ _ _ _ _ g1 g2 g3
    (one_up _ _ _ θ i d θ0 i0 h h1 κ F1 κ0 hκ e1 f1) (one_up _ _ _ θ i d θ0 i0 h h2 κ F2 κ0 hκ e2 f2) (one_up _ _ _ θ i d θ0 i0 h h3 κ F3 κ0 hκ e3 f3))

include θ0 i0 h h1 h2 h3 in
/-- **one link from below** -/
theorem lo (F1 F2 F3 ia ib ic g : Q)
    (e1 : ratR.mul (dn (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.add X.x (ratR.neg u.v.x))) F1 = ratR.one) (e2 : ratR.mul (dn (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.add X.y (ratR.neg u.v.y))) F2 = ratR.one)
    (e3 : ratR.mul (dn (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.add X.z (ratR.neg u.v.z))) F3 = ratR.one)
    (f1 : ratO.le ratR.zero F1) (f2 : ratO.le ratR.zero F2) (f3 : ratO.le ratR.zero F3)
    (ha : ratR.mul (ratR.add ratR.one (qa c.v.x u.v.x)) ia = ratR.one) (hb : ratR.mul (ratR.add ratR.one (qa c.v.y u.v.y)) ib = ratR.one) (hc' : ratR.mul (ratR.add ratR.one (qa c.v.z u.v.z)) ic = ratR.one)
    (a1 : ratO.le ratR.zero ia) (b1 : ratO.le ratR.zero ib) (c1 : ratO.le ratR.zero ic)
    (hz : ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one g) (zf (qm ratR (qc ratR c) u).w)) (ratR.mul (ratR.mul (ratR.add ratR.one (qa c.v.x u.v.x)) (ratR.add ratR.one (qa c.v.y u.v.y))) (ratR.add ratR.one (qa c.v.z u.v.z))))) :
    ratO.le (ratR.mul (ratR.mul F1 F2) F3) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ee i d)) (ratR.add ratR.one (ee i d))) (ratR.add ratR.one (ee i d))) (ratR.mul (ratR.add ratR.one g) (zf (qm ratR (qc ratR c) u).w))) := by
  have t := mul3 _ _ _ _ _ _ _ f1 f2 f3 (one_lo _ _ _ θ i d θ0 i0 h h1 F1 ia e1 f1 ha a1) (one_lo _ _ _ θ i d θ0 i0 h h2 F2 ib e2 f2 hb b1) (one_lo _ _ _ θ i d θ0 i0 h h3 F3 ic e3 f3 hc' c1)
  have m0 := nn_add ratR ratO _ _ RootLow.o1 (ee_0 _ _ i d i0 h1)
  exact ratO.le_trans _ _ _ t (ExpProdTail.mul_le_l ratR ratO _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ m0 m0) m0) (last _ _ _ ratR.zero _ _ _ _ g ha hb hc' a1 b1 c1 hz))
end

end PeakFn
#print axioms PeakFn.inv
#print axioms PeakFn.ev
#print axioms PeakFn.fa
#print axioms PeakFn.qq
#print axioms PeakFn.ee_0
#print axioms PeakFn.one_up
#print axioms PeakFn.one_lo
#print axioms PeakFn.mul3
#print axioms PeakFn.last
#print axioms PeakFn.crd
#print axioms PeakFn.up
#print axioms PeakFn.lo
