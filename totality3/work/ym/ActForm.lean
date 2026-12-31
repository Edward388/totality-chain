/-
  ym/ActForm — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route a, part 3): the exponent of the kernel of a
  slice at two points of the chart, with a gauge transformation near 1, is one quadratic form.
    up_ga    the space part does not change under a gauge transformation
    two_ac   2 (Mx − ax(x, h y)) = a T₂(x, h y) + b (2 df(x) + 2 df(y)), exactly
    Qf       the form a Gt + b (Fx(z) + Fx(z'))
    up, lo   **e · 2 (Mx − ax(emb z, h emb z')) ≤ (e + e²) Qf + Er and e · Qf ≤ (e + e²) · 2 (Mx − ax(emb z, h emb z')) + Er**
  The error Er contains the numbers of the links and of the plaquettes, so it is not uniform in the box.  The form still depends on the
  holonomies of z and z' and has terms of first order.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TimeSum
import ym.TimeCut

namespace ActForm

open YMChain UVRec
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap (H4 qn qm qc)
open SliceGp (Cf vl vl_un ax)
open SU2Char (cN)
open CurlMove (m1 plq)
open PlaqMove (Nb)
open KerChart (emb)
open GaussSum (sm)
open GaugeAct (ga vl_ga Cl)
open ChartQuad (Bs yy Fx E2 sz)
open PlaqBack (er)
open GridUn (Al)
open GaugeNear (T2)
open TrunStep (Mx)
open FlatStep (pl)
open TimeCut (tt two_g)
open TimeSum (Gt el)

section
variable (v n : Nat) (s t : Nat → Nat) (P : List (Nat × Nat × Nat × Nat)) (hP : ∀ p, p ∈ P → Cl n s t p)

include hP in
/-- **the space part is invariant** -/
theorem up_ga (h : Cf ratR v) (z : Cf ratR n) : sm ratR (pl ratR (vl ratR n (ga v n s t h z))) P = sm ratR (pl ratR (vl ratR n z)) P :=
  GaugeAct.sm_cgm _ _ P (fun p hp => by
    have u : ∀ i, qn ratR (vl ratR v h i) = ratR.one := vl_un ratR v h
    obtain ⟨l1, l2, l3, l4, c1, c2, c3, c4⟩ := hP p hp
    unfold FlatStep.pl
    rw [vl_ga v n s t h z _ l1, vl_ga v n s t h z _ l2, vl_ga v n s t h z _ l3, vl_ga v n s t h z _ l4, c1, c2, c3, c4]
    exact GaugeAct.pe _ _ _ _ _ _ _ _ (u _) (u _) (u _) (u _))

/-- twice the defect of the exponent -/
def A2 (a b : Q) (L : List Nat) (x y : Cf ratR n) : Q :=
  ratR.add (ratR.add (Mx a b L P) (ratR.neg (ax ratR a b L P n x y))) (ratR.add (Mx a b L P) (ratR.neg (ax ratR a b L P n x y)))

include hP in
/-- **the exponent at a pair** -/
theorem two_ac (a b : Q) (L : List Nat) (h : Cf ratR v) (x y : Cf ratR n) :
    A2 n P a b L x (ga v n s t h y) = ratR.add (ratR.mul a (tt n L x (ga v n s t h y)))
      (ratR.mul b (ratR.add (ratR.add (SliceCut.df n P x) (SliceCut.df n P x)) (ratR.add (SliceCut.df n P y) (SliceCut.df n P y)))) := by
  have e : ax ratR a b L P n x (ga v n s t h y) = ratR.add (ratR.mul a (sm ratR (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n (ga v n s t h y) l)) L))
      (ratR.mul b (ratR.add (sm ratR (pl ratR (vl ratR n x)) P) (sm ratR (pl ratR (vl ratR n (ga v n s t h y))) P))) := rfl
  have e2 : tt n L x (ga v n s t h y) = _ := two_g (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n (ga v n s t h y) l)) L
  rw [e2]
  unfold A2
  rw [e, up_ga v n s t P hP h y]
  unfold TrunStep.Mx SliceCut.df
  generalize sm ratR (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n (ga v n s t h y) l)) L = s1
  generalize sm ratR (pl ratR (vl ratR n x)) P = s2
  generalize sm ratR (pl ratR (vl ratR n y)) P = s3
  generalize cN ratR L.length = z1
  generalize cN ratR P.length = z2
  lib_ring
end

section
variable (q m v : Nat) (s t : Nat → Nat) (z z' : Cf ratR 3 × Cf ratR (m + m)) (h : Cf ratR v) (P : List (Nat × Nat × Nat × Nat))
  (hP : ∀ p, p ∈ P → Cl (m + m + 3 + m) s t p) (a b : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (L : List Nat) (hL : ∀ l, l ∈ L → l < m + m + 3 + m) (c : Q) (c0 : ratO.le ratR.zero c) (δ : Q) (hh : ∀ i, CurlMove.Sm ratR ratO c (vl ratR v h i))
  (hy : ∀ l, l ∈ L → CurlMove.Sm ratR ratO c (yy q m z' l)) (hc : ∀ l, l ∈ L → Nb ratR ratO (m1 ratR (qm ratR (Bs q m z'.1 l) (qc ratR (Bs q m z.1 l)))) δ)
  (η : Q) (η0 : ratO.le ratR.zero η) (al : Al η (m + m) z.2) (al' : Al η (m + m) z'.2) (p : Q)
  (hp : ∀ r, r ∈ P → Nb ratR ratO (m1 ratR (plq ratR (Bs q m z.1) r)) p) (hp' : ∀ r, r ∈ P → Nb ratR ratO (m1 ratR (plq ratR (Bs q m z'.1) r)) p)
  (e : Q) (e0 : ratO.le ratR.zero e)

/-- the quadratic form -/
def Qf : Q := ratR.add (ratR.mul a (Gt q m v s t z z' h L)) (ratR.mul b (ratR.add (Fx q m P z) (Fx q m P z')))
/-- the error, for nl links and np plaquettes -/
def Er (a b : Q) (nl np : Nat) (c δ η p e : Q) : Q :=
  ratR.add (ratR.mul a (ratR.mul (cN ratR nl) (el e c δ))) (ratR.mul b (ratR.add (ratR.mul (cN ratR np) (er ratR e (sz η) p)) (ratR.mul (cN ratR np) (er ratR e (sz η) p))))

include hP in
theorem a2_q : A2 (m + m + 3 + m) P a b L (emb q m z) (ga v (m + m + 3 + m) s t h (emb q m z')) =
    ratR.add (ratR.mul a (T2 q m v s t L z z' h)) (ratR.mul b (ratR.add (E2 q m P z) (E2 q m P z'))) :=
  two_ac v (m + m + 3 + m) s t P hP a b L h (emb q m z) (emb q m z')

include hP a0 b0 hL c0 hh hy hc η0 al al' hp hp' e0 in
/-- **the exponent from above by the form** -/
theorem up : ratO.le (ratR.mul e (A2 (m + m + 3 + m) P a b L (emb q m z) (ga v (m + m + 3 + m) s t h (emb q m z'))))
    (ratR.add (ratR.mul (ratR.add e (ratR.mul e e)) (Qf q m v s t z z' h P a b L)) (Er a b L.length P.length c δ η p e)) := by
  rw [a2_q q m v s t z z' h P hP a b L]
  have h1 := ratO.mul_nonneg _ _ a0 (to_sub ratR ratO _ _ (TimeSum.up q m v s t z z' h L hL c c0 δ hh hy hc e e0))
  have h2 := ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ (ChartQuad.act_up q m P η η0 z al e e0 p hp))
  have h3 := ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ (ChartQuad.act_up q m P η η0 z' al' e e0 p hp'))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h1 (nn_add ratR ratO _ _ h2 h3)) ?_
  unfold Qf Er
  generalize T2 q m v s t L z z' h = x1
  generalize Gt q m v s t z z' h L = x2
  generalize E2 q m P z = x3
  generalize E2 q m P z' = x4
  generalize Fx q m P z = x5
  generalize Fx q m P z' = x6
  generalize ratR.mul (cN ratR L.length) (el e c δ) = x7
  generalize ratR.mul (cN ratR P.length) (er ratR e (sz η) p) = x8
  lib_ring

include hP a0 b0 hL c0 hh hy hc η0 al al' hp hp' e0 in
/-- **the exponent from below by the form** -/
theorem lo : ratO.le (ratR.mul e (Qf q m v s t z z' h P a b L))
    (ratR.add (ratR.mul (ratR.add e (ratR.mul e e)) (A2 (m + m + 3 + m) P a b L (emb q m z) (ga v (m + m + 3 + m) s t h (emb q m z')))) (Er a b L.length P.length c δ η p e)) := by
  rw [a2_q q m v s t z z' h P hP a b L]
  have h1 := ratO.mul_nonneg _ _ a0 (to_sub ratR ratO _ _ (TimeSum.lo q m v s t z z' h L hL c c0 δ hh hy hc e e0))
  have h2 := ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ (ChartQuad.act_lo q m P η η0 z al e e0 p hp))
  have h3 := ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ (ChartQuad.act_lo q m P η η0 z' al' e e0 p hp'))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h1 (nn_add ratR ratO _ _ h2 h3)) ?_
  unfold Qf Er
  generalize T2 q m v s t L z z' h = x1
  generalize Gt q m v s t z z' h L = x2
  generalize E2 q m P z = x3
  generalize E2 q m P z' = x4
  generalize Fx q m P z = x5
  generalize Fx q m P z' = x6
  generalize ratR.mul (cN ratR L.length) (el e c δ) = x7
  generalize ratR.mul (cN ratR P.length) (er ratR e (sz η) p) = x8
  lib_ring
end

end ActForm
#print axioms ActForm.up_ga
#print axioms ActForm.two_ac
#print axioms ActForm.a2_q
#print axioms ActForm.up
#print axioms ActForm.lo
