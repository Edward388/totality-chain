/-
  ym/CutAvg — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7h): the powers of the cut kernel of a slice are the
  averages over the time links of the powers of the kernel before the average.
  G is a weight on the configurations, a polynomial of degree D in every link, which is invariant under the gauge transformations.
    ve_ri    the sum of z ↦ G(z) V(x, z) pow_G(V)(m, z, y) is invariant under right translations (hR of CutLift.liftc)
    avg      **pow_G(W)(x, y) = Σ_h u(h) pow_G(V)(x, h y)** (pr of CutLift.liftc)
    df_ga, gq_ga   the plaquette energy and the polynomial weight of ym/PolySg are invariant under the gauge transformations
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CutInv

namespace CutAvg

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss
open SU2Char (cN)
open LargeCut (ws)
open PolySg (gq)

section
variable (n v : Nat) (s t : Nat → Nat) (P : List (Nat × Nat × Nat × Nat)) (hP : ∀ p, p ∈ P → Cl n s t p)

include hP in
/-- the energy of the plaquettes is gauge invariant -/
theorem df_ga (h : Cf ratR v) (z : Cf ratR n) : SliceCut.df n P (ga v n s t h z) = SliceCut.df n P z := by
  have u : ∀ i, qn ratR (vl ratR v h i) = ratR.one := vl_un ratR v h
  have e : sm ratR (FlatStep.pl ratR (vl ratR n (ga v n s t h z))) P = sm ratR (FlatStep.pl ratR (vl ratR n z)) P := sm_cgm _ _ P (fun p hp => by
    obtain ⟨l1, l2, l3, l4, c1, c2, c3, c4⟩ := hP p hp
    unfold FlatStep.pl
    rw [vl_ga v n s t h z _ l1, vl_ga v n s t h z _ l2, vl_ga v n s t h z _ l3, vl_ga v n s t h z _ l4, c1, c2, c3, c4]
    exact pe _ _ _ _ _ _ _ _ (u _) (u _) (u _) (u _))
  unfold SliceCut.df
  rw [e]

include hP in
/-- the polynomial weight is gauge invariant -/
theorem gq_ga (ρ : Q) (M M' : Nat) (h : Cf ratR v) (z : Cf ratR n) : gq n P ρ M M' (ga v n s t h z) = gq n P ρ M M' z := by
  unfold PolySg.gq PolySg.uq
  rw [df_ga n v s t P hP h z]
end

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat)
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (G : Cf ratR n → Q) (D : Nat) (hG : PN D n G)

include hG in
theorem ve_pn (m : Nat) (x y : Cf ratR n) :
    PN (D + (dgr a b L P N + dgr a b L P N)) n (fun z => ratR.mul (G z) (ratR.mul ((Ve n a b L P N) x z) (pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m z y))) := by
  have tV : TK (dgr a b L P N) n (Ve n a b L P N) := SliceTK.tk_po n 4 _ (SliceTK.tk_ax n a b L P) _
  exact pn_mu _ _ n _ _ hG (pn_mu _ _ n _ _ (tk_y _ n _ x tV) (tk_x _ n _ y (tk_pow n _ (ln l1 n) _ _ tV m)))

variable (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : D + (dgr a b L P N + dgr a b L P N) ≤ E)

include hG hq hE in
/-- **the invariance of the sums, before the average** -/
theorem ve_ri (m : Nat) (x y : Cf ratR n) :
    Ri ratR (cfG ratR n) (wn w1 n) (ln l1 n) (fun z => ratR.mul (G z) (ratR.mul ((Ve n a b L P N) x z) (pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m z y))) :=
  (conf w1 l1 E hq n _ (pn_le _ E hE n _ (ve_pn n a b L P N w1 l1 G D hG m x y))).1

variable (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p) (w11 : sm ratR w1 l1 = ratR.one) (hE' : n * (dgr a b L P N * 2) ≤ E)
  (Gi : ∀ h z, G (ga v n s t h z) = G z)

include hG hq hE hL hP w11 hE' Gi in
/-- **one average is enough for the cut kernel** -/
theorem avg (m : Nat) (x y : Cf ratR n) :
    pow ratR (ws ratR (wn w1 n) G) (Wt n v s t a b L P N w1 l1) (ln l1 n) m x y = I ratR (wn w1 v) (ln l1 v) (fun h => pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m x (ga v n s t h y)) := by
  have H := conf w1 l1 E hq n
  have hv := conf w1 l1 E hq v
  have U := wn_one w1 l1 w11 v
  have ac := fun g h x => ga_mu v n s t g h x
  have V1 : ∀ h x y, (Ve n a b L P N) (ga v n s t h x) (ga v n s t h y) = (Ve n a b L P N) x y := fun h x y => congrArg (JointPoly.po (cof (Mx a b L P) N)) (ax_ga v n s t a b L P hL hP h x y)
  have j : ∀ x, JointPoly.JN (dgr a b L P N) n (fun y => (Ve n a b L P N) x y) := fun x => JointPoly.jn_po 4 n _ (jn_ax n a b L P x) _
  have iA : ∀ m' h x y, I ratR (ws ratR (wn w1 n) G) (ln l1 n) (fun z => ratR.mul ((Ve n a b L P N) x (ga v n s t h z)) (pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m' (ga v n s t h z) y)) =
      I ratR (ws ratR (wn w1 n) G) (ln l1 n) (fun z => ratR.mul ((Ve n a b L P N) x z) (pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m' z y)) := fun m' h x y => by
    refine (LargeCut.ws_I ratR (wn w1 n) (ln l1 n) G _).trans (Eq.trans ?_ (LargeCut.ws_I ratR (wn w1 n) (ln l1 n) G _).symm)
    refine (I_cg ratR (wn w1 n) (ln l1 n) _ (fun z => (fun z => ratR.mul (G z) (ratR.mul ((Ve n a b L P N) x z) (pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m' z y))) (ga v n s t h z)) (fun z => ?_)).trans
      (inv_ga v n E (wn w1 n) (ln l1 n) H s t h (fun z => ratR.mul (G z) (ratR.mul ((Ve n a b L P N) x z) (pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m' z y)))
        (pn_le _ E hE n _ (ve_pn n a b L P N w1 l1 G D hG m' x y)))
    show ratR.mul (G z) _ = ratR.mul (G (ga v n s t h z)) _
    rw [Gi h z]
  have pg : ∀ m' x y, PN E v (fun h => pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m' x (ga v n s t h y)) := fun m' x y =>
    pn_le _ E hE' v _ (JointPoly.jn_qm (dgr a b L P N) 2 n _ (GaugeAct.jn_pow n (ws ratR (wn w1 n) G) (ln l1 n) _ _ j m' x) v _ (qm_ga v n s t y))
  have iL : ∀ m' g x y, I ratR (wn w1 v) (ln l1 v) (fun h => pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m' x (ga v n s t ((cfG ratR v).mu g h) y)) =
      I ratR (wn w1 v) (ln l1 v) (fun h => pow ratR (ws ratR (wn w1 n) G) (Ve n a b L P N) (ln l1 n) m' x (ga v n s t h y)) := fun m' g x y => (hv _ (pg m' x y)).2 g
  exact GaugeProj.proj ratR (ws ratR (wn w1 n) G) (ln l1 n) (wn w1 v) (ln l1 v) (Ve n a b L P N) (cfG ratR v) (ga v n s t) ac V1 iA iL U m x y
end

end CutAvg

#print axioms CutAvg.gq_ga
#print axioms CutAvg.ve_ri
#print axioms CutAvg.avg
