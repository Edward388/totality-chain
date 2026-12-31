/-
  ym/TimeSum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route a, part 2): the time part of the action of a
  slice, with a gauge transformation near 1, is a quadratic form.
    term     at each link the two ends of the time plaquette are y B and (k · y' · B' k'* B'*) B'
    t2       the time part T2 of ym/GaugeNear is the sum of the defects of ym/LinkAbs
    Gt       the form: Σ_l |v_l − [κ_s(l) + v'_l + Ad κ'_t(l)] − (B'_l B_l* − 1)|²
    up, lo   **s T2 ≤ (s + s²) Gt + |L| (1 + s)(3 b δ + 9 b²)² and the same with T2 and Gt exchanged**
  Hypotheses: the values of the transformation and the small coordinates of z' are at distance at most b from 1 (ym/ChartQuad.yy_sm gives the
  second one), and |B'_l B_l* − 1| ≤ δ for the base links at the holonomies of z and z'.  The error contains the number of the links, so it is not
  uniform in the box.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkAbs
import ym.GaugeNear

namespace TimeSum

open YMChain LibRat QBinom UVRec SheetSum
open TwistGap (H4 qn qm qc)
open RectStokes (qm_assoc inv_l qm_one un_mul)
open LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open SliceGp (Cf vl vl_un)
open SU2Char (cN)
open CurlMove (m1)
open PlaqMove (Nb)
open KerChart (emb)
open GaussSum (sm)
open GaugeAct (ga vl_ga)
open ChartQuad (Bs yy bs_un)
open GaugeNear (T2)
open LinkAbs (yn gt eg)
open TimeQuad (dt)

section
variable (q m v : Nat) (s t : Nat → Nat) (z z' : Cf ratR 3 × Cf ratR (m + m)) (h : Cf ratR v)

theorem yy_un (z : Cf ratR 3 × Cf ratR (m + m)) (l : Nat) : qn ratR (yy q m z l) = ratR.one :=
  un_mul ratR _ _ (vl_un ratR _ _ _) (by rw [RectStokes.qn_qc]; exact bs_un q m z.1 l)

theorem yy_bs (z : Cf ratR 3 × Cf ratR (m + m)) (l : Nat) : vl ratR (m + m + 3 + m) (emb q m z) l = qm ratR (yy q m z l) (Bs q m z.1 l) := by
  unfold ChartQuad.yy
  rw [qm_assoc, inv_l ratR _ (bs_un q m z.1 l), qm_one]

/-- the defect at a link -/
def dl (l : Nat) : Q := dt ratR (yy q m z l) (yn ratR (vl ratR v h (s l)) (yy q m z' l) (vl ratR v h (t l)) (Bs q m z'.1 l)) (Bs q m z.1 l) (Bs q m z'.1 l)
/-- the form at a link -/
def gl (l : Nat) : Q := qn ratR (gt ratR (vl ratR v h (s l)) (yy q m z' l) (vl ratR v h (t l)) (Bs q m z'.1 l) (yy q m z l) (Bs q m z.1 l))

theorem term (l : Nat) (hl : l < m + m + 3 + m) : vl ratR (m + m + 3 + m) (ga v (m + m + 3 + m) s t h (emb q m z')) l =
    qm ratR (yn ratR (vl ratR v h (s l)) (yy q m z' l) (vl ratR v h (t l)) (Bs q m z'.1 l)) (Bs q m z'.1 l) := by
  rw [vl_ga v _ s t h _ l hl, yy_bs q m z' l]
  exact LinkAbs.ab ratR _ _ _ _ (bs_un q m z'.1 l)

/-- **the time part of the action** -/
theorem t2 (L : List Nat) (hL : ∀ l, l ∈ L → l < m + m + 3 + m) : T2 q m v s t L z z' h = sm ratR (dl q m v s t z z' h) L :=
  GaugeAct.sm_cgm _ _ L (fun l hl => by
    rw [term q m v s t z' h l (hL l hl), yy_bs q m z l]
    rfl)

/-- the quadratic form -/
def Gt (L : List Nat) : Q := sm ratR (gl q m v s t z z' h) L

variable (L : List Nat) (hL : ∀ l, l ∈ L → l < m + m + 3 + m) (b : Q) (b0 : ratO.le ratR.zero b) (δ : Q) (hh : ∀ i, CurlMove.Sm ratR ratO b (vl ratR v h i))
  (hy : ∀ l, l ∈ L → CurlMove.Sm ratR ratO b (yy q m z' l)) (hc : ∀ l, l ∈ L → Nb ratR ratO (m1 ratR (qm ratR (Bs q m z'.1 l) (qc ratR (Bs q m z.1 l)))) δ)
  (e : Q) (e0 : ratO.le ratR.zero e)

/-- the error at a link -/
def el (e b δ : Q) : Q := ratR.mul (ratR.add ratR.one e) (ratR.mul (eg ratR b δ) (eg ratR b δ))

include hL b0 hh hy hc e0 in
/-- **the time part from above** -/
theorem up : ratO.le (ratR.mul e (T2 q m v s t L z z' h)) (ratR.add (ratR.mul (ratR.add e (ratR.mul e e)) (Gt q m v s t z z' h L)) (ratR.mul (cN ratR L.length) (el e b δ))) := by
  rw [t2 q m v s t z z' h L hL]
  exact TimeQuad.sums ratR ratO (dl q m v s t z z' h) (gl q m v s t z z' h) _ _ _ L (fun l hl =>
    LinkAbs.up ratR ratO PolyLoss.rtQ IntBox.one_nn' b b0 _ _ _ _ (bs_un q m z'.1 l) (hh _) (hy l hl) (hh _) _ _ (yy_un q m z l) (bs_un q m z.1 l) δ (hc l hl) e e0)

include hL b0 hh hy hc e0 in
/-- **the time part from below** -/
theorem lo : ratO.le (ratR.mul e (Gt q m v s t z z' h L)) (ratR.add (ratR.mul (ratR.add e (ratR.mul e e)) (T2 q m v s t L z z' h)) (ratR.mul (cN ratR L.length) (el e b δ))) := by
  rw [t2 q m v s t z z' h L hL]
  exact TimeQuad.sums ratR ratO (gl q m v s t z z' h) (dl q m v s t z z' h) _ _ _ L (fun l hl =>
    LinkAbs.lo ratR ratO PolyLoss.rtQ IntBox.one_nn' b b0 _ _ _ _ (bs_un q m z'.1 l) (hh _) (hy l hl) (hh _) _ _ (yy_un q m z l) (bs_un q m z.1 l) δ (hc l hl) e e0)
end

end TimeSum
#print axioms TimeSum.yy_un
#print axioms TimeSum.yy_bs
#print axioms TimeSum.term
#print axioms TimeSum.t2
#print axioms TimeSum.up
#print axioms TimeSum.lo
