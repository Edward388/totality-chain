/-
  ym/LinkPeak — T45, CL1-b3 (Band0, region of BandP, step 47m-15dz): **the function of the cell on one link against a product of three functions of one variable**.
  The function of the cell on a link is a power of z = (1 + re(c⁻¹ u))/2 with c the point of the grid and u the link.  With a_j = (c_j − u_j)²/4 for the coordinate j:
    dist     4 (1 − z) = |c − u|²
    upper    **z ≤ (1 − a_1)(1 − a_2)(1 − a_3) for all unit c and u**
    lower    **z ≥ (1 − a_1)(1 − a_2)(1 − a_3) − (a_1 a_2 + a_2 a_3 + a_3 a_1) − a_0**
    im       the coordinate of the point v of the grid is 2 v_j − 2 v_j |v|²/(1 + |v|²)
    young    (s + t)² ≤ (1 + θ) s² + (1 + 1/θ) t², to go from c_j to 2 v_j
  With ym/PeakSum each of the three factors is summed over its own coordinate.  The sum itself is not done here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PeakSum
import ym.CayLink

namespace LinkPeak

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 V3 qm qc qn)
open CayLink (cy sv nr_e)
open WedgeLoss (hf)
open LinkMass (hh1)
open BmpMean (zf hf0)

/-- the square of a difference -/
def sq (a b : Q) : Q := ratR.mul (ratR.add a (ratR.neg b)) (ratR.add a (ratR.neg b))
/-- one quarter of it -/
def qa (a b : Q) : Q := ratR.mul (ratR.mul hf hf) (sq a b)
def on (x : Q) : Q := ratR.add ratR.one (ratR.neg x)

theorem q4 (x : Q) : ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul hf hf) x) = x := by
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add hf hf) (ratR.add hf hf)) x) ?_ ?_
  · generalize hf = h
    lib_ring
  · rw [hh1, ratR.one_mul, ratR.one_mul]

theorem qn_e (c : H4 Q) : qn ratR c = ratR.add (ratR.mul c.w c.w) (ratR.add (ratR.add (ratR.mul c.v.x c.v.x) (ratR.mul c.v.y c.v.y)) (ratR.mul c.v.z c.v.z)) := by
  cases c with | mk w v =>
  cases v
  dsimp only [qn, TwistGap.nr, TwistGap.dot]

set_option maxRecDepth 100000 in
/-- **the distance** -/
theorem dist (c u : H4 Q) (hc : qn ratR c = ratR.one) (hu : qn ratR u = ratR.one) :
    on (zf (qm ratR (qc ratR c) u).w) = ratR.add (qa c.w u.w) (ratR.add (ratR.add (qa c.v.x u.v.x) (qa c.v.y u.v.y)) (qa c.v.z u.v.z)) := by
  have w : (qm ratR (qc ratR c) u).w = ratR.add (ratR.mul c.w u.w) (ratR.add (ratR.add (ratR.mul c.v.x u.v.x) (ratR.mul c.v.y u.v.y)) (ratR.mul c.v.z u.v.z)) := by
    cases c with | mk a v =>
    cases v
    cases u with | mk b y =>
    cases y
    dsimp only [qm, qc, TwistGap.dot, TwistGap.ng]
    lib_ring
  rw [qn_e] at hc hu
  rw [w]
  unfold on zf qa sq
  generalize c.w = c0 at hc ⊢
  generalize c.v.x = c1 at hc ⊢
  generalize c.v.y = c2 at hc ⊢
  generalize c.v.z = c3 at hc ⊢
  generalize u.w = u0 at hu ⊢
  generalize u.v.x = u1 at hu ⊢
  generalize u.v.y = u2 at hu ⊢
  generalize u.v.z = u3 at hu ⊢
  have e := hh1
  generalize hf = h at e ⊢
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul h h) (ratR.add ratR.one ratR.one)) (ratR.neg (ratR.mul (ratR.mul (ratR.add h h) h) (ratR.add (ratR.mul c0 u0) (ratR.add (ratR.add (ratR.mul c1 u1) (ratR.mul c2 u2)) (ratR.mul c3 u3)))))) ?_ ?_
  · have f : ratR.mul (ratR.mul h h) (ratR.add ratR.one ratR.one) = h := Eq.trans (b := ratR.mul (ratR.add h h) h) (by lib_ring) (by rw [e, ratR.one_mul])
    have g : ratR.one = ratR.add h h := e.symm
    rw [f, e, ratR.one_mul]
    generalize ratR.add (ratR.mul c0 u0) (ratR.add (ratR.add (ratR.mul c1 u1) (ratR.mul c2 u2)) (ratR.mul c3 u3)) = t
    refine Eq.trans (b := ratR.add (ratR.add h h) (ratR.neg (ratR.mul h (ratR.add ratR.one t)))) (by rw [e]) ?_
    lib_ring
  · refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul h h) (ratR.add (ratR.add (ratR.mul c0 c0) (ratR.add (ratR.add (ratR.mul c1 c1) (ratR.mul c2 c2)) (ratR.mul c3 c3))) (ratR.add (ratR.mul u0 u0) (ratR.add (ratR.add (ratR.mul u1 u1) (ratR.mul u2 u2)) (ratR.mul u3 u3)))))
      (ratR.neg (ratR.mul (ratR.mul (ratR.add h h) h) (ratR.add (ratR.mul c0 u0) (ratR.add (ratR.add (ratR.mul c1 u1) (ratR.mul c2 u2)) (ratR.mul c3 u3)))))) (by rw [hc, hu]) ?_
    lib_ring

theorem qa_0 (a b : Q) : ratO.le ratR.zero (qa a b) := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hf0 hf0) (SphPos.sq0 _)

set_option maxRecDepth 100000 in
/-- a coordinate of a unit quaternion -/
theorem qa_1 (a b s t : Q) (ha : ratR.add (ratR.mul a a) s = ratR.one) (hb : ratR.add (ratR.mul b b) t = ratR.one) (s0 : ratO.le ratR.zero s) (t0 : ratO.le ratR.zero t) : ratO.le ratR.zero (on (qa a b)) := by
  have k := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hf0 hf0) (nn_add ratR ratO _ _ (SphPos.sq0 (ratR.add a b)) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s0 s0) (nn_add ratR ratO _ _ t0 t0)))
  refine ratO.le_trans _ _ _ k (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul hf hf) (ratR.add (ratR.add (ratR.add (ratR.mul a a) s) (ratR.add (ratR.mul a a) s)) (ratR.add (ratR.add (ratR.mul b b) t) (ratR.add (ratR.mul b b) t)))) (ratR.neg (qa a b))) ?_ ?_
  · unfold qa sq
    generalize hf = h
    lib_ring
  · rw [ha, hb]
    refine congrArg (fun x => ratR.add x (ratR.neg (qa a b))) (Eq.trans (b := ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul hf hf) ratR.one)) ?_ (q4 ratR.one))
    generalize hf = h
    lib_ring

/-- three factors -/
theorem p_up (a b c : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (c0 : ratO.le ratR.zero c) (c1 : ratO.le ratR.zero (on c)) :
    ratO.le (on (ratR.add (ratR.add a b) c)) (ratR.mul (ratR.mul (on a) (on b)) (on c)) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ a0 b0) c1) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ a0 b0) c0)) ?_
  unfold on
  lib_ring
theorem p_lo (a b c : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (c0 : ratO.le ratR.zero c) :
    ratO.le (ratR.mul (ratR.mul (on a) (on b)) (on c)) (ratR.add (on (ratR.add (ratR.add a b) c)) (ratR.add (ratR.add (ratR.mul a b) (ratR.mul b c)) (ratR.mul c a))) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ a0 b0) c0) ?_
  unfold on
  lib_ring

/-- the product of the three functions -/
def Pr (c u : H4 Q) : Q := ratR.mul (ratR.mul (on (qa c.v.x u.v.x)) (on (qa c.v.y u.v.y))) (on (qa c.v.z u.v.z))

/-- **from above** -/
theorem upper (c u : H4 Q) (hc : qn ratR c = ratR.one) (hu : qn ratR u = ratR.one) : ratO.le (zf (qm ratR (qc ratR c) u).w) (Pr c u) := by
  have d := dist c u hc hu
  have z : ratO.le ratR.zero (on (qa c.v.z u.v.z)) := by
    rw [qn_e] at hc hu
    refine qa_1 _ _ (ratR.add (ratR.mul c.w c.w) (ratR.add (ratR.mul c.v.x c.v.x) (ratR.mul c.v.y c.v.y))) (ratR.add (ratR.mul u.w u.w) (ratR.add (ratR.mul u.v.x u.v.x) (ratR.mul u.v.y u.v.y))) (Eq.trans ?_ hc) (Eq.trans ?_ hu)
      (nn_add ratR ratO _ _ (SphPos.sq0 _) (nn_add ratR ratO _ _ (SphPos.sq0 _) (SphPos.sq0 _))) (nn_add ratR ratO _ _ (SphPos.sq0 _) (nn_add ratR ratO _ _ (SphPos.sq0 _) (SphPos.sq0 _)))
    · lib_ring
    · lib_ring
  refine ratO.le_trans _ _ _ ?_ (p_up _ _ _ (qa_0 _ _) (qa_0 _ _) (qa_0 _ _) z)
  refine of_cert ratR ratO _ _ _ (qa_0 c.w u.w) ?_
  generalize ratR.add (ratR.add (qa c.v.x u.v.x) (qa c.v.y u.v.y)) (qa c.v.z u.v.z) = s at d ⊢
  generalize qa c.w u.w = a at d ⊢
  generalize zf (qm ratR (qc ratR c) u).w = t at d ⊢
  unfold on at d ⊢
  refine Eq.trans (b := ratR.add (ratR.add ratR.one (ratR.neg t)) (ratR.neg s)) (by lib_ring) ?_
  rw [d]
  lib_ring

/-- **from below** -/
theorem lower (c u : H4 Q) (hc : qn ratR c = ratR.one) (hu : qn ratR u = ratR.one) :
    ratO.le (Pr c u) (ratR.add (zf (qm ratR (qc ratR c) u).w)
      (ratR.add (qa c.w u.w) (ratR.add (ratR.add (ratR.mul (qa c.v.x u.v.x) (qa c.v.y u.v.y)) (ratR.mul (qa c.v.y u.v.y) (qa c.v.z u.v.z))) (ratR.mul (qa c.v.z u.v.z) (qa c.v.x u.v.x))))) := by
  have d := dist c u hc hu
  have p := p_lo _ _ _ (qa_0 c.v.x u.v.x) (qa_0 c.v.y u.v.y) (qa_0 c.v.z u.v.z)
  refine ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_)
  generalize ratR.add (ratR.add (ratR.mul (qa c.v.x u.v.x) (qa c.v.y u.v.y)) (ratR.mul (qa c.v.y u.v.y) (qa c.v.z u.v.z))) (ratR.mul (qa c.v.z u.v.z) (qa c.v.x u.v.x)) = r
  generalize ratR.add (ratR.add (qa c.v.x u.v.x) (qa c.v.y u.v.y)) (qa c.v.z u.v.z) = s at d ⊢
  generalize qa c.w u.w = a at d ⊢
  generalize zf (qm ratR (qc ratR c) u).w = t at d ⊢
  unfold on at d ⊢
  have e : s = ratR.add (ratR.add ratR.one (ratR.neg t)) (ratR.neg a) := by
    rw [d]
    lib_ring
  rw [e]
  lib_ring

/-! ## the coordinates of the grid -/

/-- the coordinate against twice the number of the grid -/
theorem im (x n i : Q) (h : ratR.mul (ratR.add ratR.one n) i = ratR.one) : ratR.mul (ratR.add i i) x = ratR.add (ratR.add x x) (ratR.neg (ratR.mul (ratR.add x x) (ratR.mul n i))) := by
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.add x x) (ratR.mul (ratR.add ratR.one n) i)) (ratR.neg (ratR.mul (ratR.add x x) (ratR.mul n i)))) (by lib_ring) ?_
  rw [h]
  lib_ring

/-- **two parts of a square** -/
theorem young (s t θ i : Q) (i0 : ratO.le ratR.zero i) (h : ratR.mul θ i = ratR.one) :
    ratO.le (ratR.mul (ratR.add s t) (ratR.add s t)) (ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul s s)) (ratR.mul (ratR.add ratR.one i) (ratR.mul t t))) := by
  -- i (θ s − t)² = θ s² − 2 s t + i t²
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (SphPos.sq0 (ratR.add (ratR.mul θ s) (ratR.neg t)))) ?_
  refine Eq.trans (b := ratR.add (ratR.mul θ (ratR.mul s s)) (ratR.add (ratR.neg (ratR.add (ratR.mul s t) (ratR.mul s t))) (ratR.mul i (ratR.mul t t)))) (by lib_ring) ?_
  refine Eq.trans ?_ (Eq.trans (b := ratR.add (ratR.mul (ratR.mul θ i) (ratR.mul θ (ratR.mul s s))) (ratR.add (ratR.neg (ratR.mul (ratR.mul θ i) (ratR.add (ratR.mul s t) (ratR.mul s t)))) (ratR.mul i (ratR.mul t t)))) rfl (by lib_ring))
  rw [h, ratR.one_mul, ratR.one_mul]

end LinkPeak
#print axioms LinkPeak.q4
#print axioms LinkPeak.qn_e
#print axioms LinkPeak.dist
#print axioms LinkPeak.qa_0
#print axioms LinkPeak.qa_1
#print axioms LinkPeak.p_up
#print axioms LinkPeak.p_lo
#print axioms LinkPeak.upper
#print axioms LinkPeak.lower
#print axioms LinkPeak.im
#print axioms LinkPeak.young
